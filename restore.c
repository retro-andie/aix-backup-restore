/*
 * restore.c - Restore files from AIX backup-format archives by name
 *
 * Reads FS_NAME_X (Version 3) and FS_NAME (Version 2) archives
 * produced by backup -i (or the backup program in this package).
 * the backup program in this package doesn't create Version 2 
 * archives
 *
 * Usage:
 *   restore -x [-vqd] [-f device] [-b blocks] [file ...]
 *   restore -r [-vqd] [-f device] [-b blocks] [file ...]
 *   restore -T|-t   [-vq]  [-f device] [-b blocks]
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <time.h>
#include <utime.h>
#include <errno.h>
#include <limits.h>
#include <fnmatch.h>

#if defined(__linux__) || defined(__SVR4)
# include <sys/sysmacros.h>
#endif

#ifndef major
# ifdef _AIX
#  include <sys/sysmacros.h>
# else
#  define major(x)    (((unsigned long)(x) >> 8) & 0xFFUL)
#  define minor(x)    ((unsigned long)(x) & 0xFFUL)
# endif
#endif

#ifndef makedev
# define makedev(ma, mi) ((dev_t)(((unsigned long)(ma) << 8) | (unsigned long)(mi)))
#endif

#ifndef PATH_MAX
# define PATH_MAX 1024
#endif

/* Archive format constants */
#define BPW          8
#define MAGIC        60011U
#define PACKED_MAGIC 60012U    /* Huffman-compressed record magic */
#define BYNAME       100
#define DEF_CLUSTER  100
#define BSIZE        1024
#define SIZSTR       16

/* Record type codes */
#define FS_VOLUME    0
#define FS_FINDEX    1
#define FS_CLRI      2
#define FS_BITS      3
#define FS_OINODE    4
#define FS_ONAME     5
#define FS_VOLEND    6
#define FS_END       7
#define FS_DINODE    8
#define FS_NAME      9
#define FS_DS        10
#define FS_NAME_X    11

/* Fixed header sizes in dwords (8 bytes each) */
#define HDR_VOLUME_DWORDS   9
#define HDR_NAMEX_DWORDS    8   /* fixed part, excluding variable-length name */
#define HDR_NAME_DWORDS     6   /* fixed part for FS_NAME */
#define HDR_END_DWORDS      1

/* btow: bytes -> dwords (round up); wtob: dwords -> bytes */
#define btow(x)  (((x) + 7) >> 3)
#define wtob(x)  ((x) << 3)

static unsigned int rd_le16(const unsigned char *b)
{
    return ((unsigned int)b[0]) | ((unsigned int)b[1] << 8);
}

static unsigned long rd_le32(const unsigned char *b)
{
    return ((unsigned long)b[0])
         | ((unsigned long)b[1] <<  8)
         | ((unsigned long)b[2] << 16)
         | ((unsigned long)b[3] << 24);
}

static unsigned char *rbuf;
static int  rbuf_sz;    /* cluster size in bytes */
static int  rbuf_pos;   /* current read offset within buffer */
static int  rbuf_fill;  /* valid bytes currently in buffer */
static int  in_fd;      /* input file descriptor */

static void rbuf_init(int cluster)
{
    rbuf_sz = cluster * 512;
    rbuf = (unsigned char *)malloc((size_t)rbuf_sz);
    if (!rbuf) {
        fprintf(stderr, "restore: out of memory\n");
        exit(2);
    }
    rbuf_pos = rbuf_fill = 0;
}

/*
 * Read one full cluster from the archive.
 * Short reads at end-of-file are zero-padded to cluster size.
 * Returns 1 if any data was read, 0 on immediate EOF.
 */
static int rbuf_refill(void)
{
    int n;
    int got  = 0;
    int want = rbuf_sz;
    unsigned char *p = rbuf;

    while (want > 0) {
        n = (int)read(in_fd, p, (size_t)want);
        if (n < 0) {
            perror("restore: read");
            exit(2);
        }
        if (n == 0)
            break;
        p    += n;
        got  += n;
        want -= n;
    }

    if (got == 0)
        return 0;   /* EOF */

    if (got < rbuf_sz)
        memset(rbuf + got, 0, (size_t)(rbuf_sz - got));

    rbuf_pos  = 0;
    rbuf_fill = rbuf_sz;
    return 1;
}

/*
 * Read exactly n bytes into dst.
 * Returns 1 on success, 0 if the archive ends before any byte is read.
 */
static int rbuf_read(unsigned char *dst, int n)
{
    int got = 0;

    while (got < n) {
        int avail = rbuf_fill - rbuf_pos;
        int take;

        if (avail <= 0) {
            if (!rbuf_refill())
                return 0;
            avail = rbuf_fill - rbuf_pos;
        }

        take = (n - got < avail) ? (n - got) : avail;
        memcpy(dst + got, rbuf + rbuf_pos, (size_t)take);
        rbuf_pos += take;
        got      += take;
    }
    return 1;
}

static void rbuf_skip(int n)
{
    unsigned char tmp[BSIZE];

    while (n > 0) {
        int want = (n < BSIZE) ? n : BSIZE;
        rbuf_read(tmp, want);
        n -= want;
    }
}

/* ------------------------------------------------------------------ */
/* Hard-link tracking                                                  */
/* ------------------------------------------------------------------ */

#define LNKTAB_SZ 2048

struct lnkent {
    unsigned long  ino;
    unsigned long  devmaj;
    unsigned long  devmin;
    char           path[PATH_MAX + 1];
    struct lnkent *next;
};

static struct lnkent *lnktab[LNKTAB_SZ];

static unsigned int lnk_hash(unsigned long ino,
                              unsigned long devmaj,
                              unsigned long devmin)
{
    return (unsigned int)((ino ^ (devmaj << 8) ^ devmin) % LNKTAB_SZ);
}

static const char *lnk_lookup(unsigned long ino,
                               unsigned long devmaj,
                               unsigned long devmin)
{
    struct lnkent *e;
    unsigned int h = lnk_hash(ino, devmaj, devmin);

    for (e = lnktab[h]; e; e = e->next)
        if (e->ino == ino && e->devmaj == devmaj && e->devmin == devmin)
            return e->path;
    return NULL;
}

static void lnk_insert(unsigned long ino,
                       unsigned long devmaj,
                       unsigned long devmin,
                       const char *path)
{
    struct lnkent *e;
    unsigned int h = lnk_hash(ino, devmaj, devmin);

    e = (struct lnkent *)malloc(sizeof(struct lnkent));
    if (!e)
        return;
    e->ino    = ino;
    e->devmaj = devmaj;
    e->devmin = devmin;
    strncpy(e->path, path, PATH_MAX);
    e->path[PATH_MAX] = '\0';
    e->next   = lnktab[h];
    lnktab[h] = e;
}

static void make_parent_dirs(const char *path)
{
    char tmp[PATH_MAX + 1];
    char *p;

    strncpy(tmp, path, PATH_MAX);
    tmp[PATH_MAX] = '\0';

    for (p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, (mode_t)0777) < 0 && errno != EEXIST) {
                /* ENOENT can happen for deeper nesting; the outer
                 * loop will build them up level by level. */
            }
            *p = '/';
        }
    }
}

/* ==================================================================  */
/* Huffman decompression                                               */
/*                                                                     */
/* Decodes the pack(1)-compatible compressed streams produced by       */
/* backup -p (PACKED_MAGIC records).                                   */
/*                                                                     */
/* Dictionary read from the compressed stream:                         */
/*   Byte 0:           maxlev                                          */
/*   Bytes 1..maxlev:  intnodes[1..maxlev] (levcount, last one -2)     */
/*   Then chars/level: intnodes[i] chars for level i                   */
/*   One extra byte:   EOF marker position indicator                   */
/*   (decoder then adds 2 to intnodes[maxlev])                         */
/* Followed by the Huffman bit stream ending with the END code.        */
/* ==================================================================  */

#define HP_MAXLEV  32
#define HP_BSIZE   1024

/*
 * Decompress `dsize' bytes from `inp' into fd_out (or discard if fd_out<0).
 * origsize is the expected uncompressed size.
 * Returns 0 on success, -1 on error.
 */
static int huffman_unpack(const unsigned char *inp, long dsize,
                          int fd_out, long origsize)
{
    int                maxlev;
    int                intnodes[HP_MAXLEV + 2];
    unsigned char      characters[256];
    unsigned char     *tree[HP_MAXLEV + 2];
    unsigned char     *eof_ptr;
    const unsigned char *end_inp = inp + dsize;
    unsigned char      outbuff[HP_BSIZE];
    unsigned char     *outp = outbuff;
    long               remaining = origsize;
    int                i, c, j;
    long               nchildren;
    int                lev, idx;
    unsigned int       ch;
    unsigned char     *p;

    if (inp >= end_inp) return -1;
    maxlev = (int)(*inp++ & 0377);
    if (maxlev <= 0 || maxlev > HP_MAXLEV) return -1;

    for (i = 1; i <= maxlev; i++) {
        if (inp >= end_inp) return -1;
        intnodes[i] = (int)(*inp++ & 0377);
    }

    eof_ptr = characters;
    for (i = 1; i <= maxlev; i++) {
        tree[i] = eof_ptr;
        for (c = intnodes[i]; c > 0; c--) {
            if (inp >= end_inp) return -1;
            if (eof_ptr >= &characters[255]) return -1;
            *eof_ptr++ = *inp++;
        }
    }

    if (inp >= end_inp) return -1;
    *eof_ptr++ = *inp++;
    intnodes[maxlev] += 2;

    nchildren = 0;
    for (i = maxlev; i >= 1; i--) {
        c = intnodes[i];
        intnodes[i] = (int)(nchildren /= 2);
        nchildren += c;
    }

    lev = 1;
    idx = 0;
    while (inp < end_inp) {
        ch = (unsigned int)*inp++;
        for (i = 7; i >= 0; i--) {
            idx *= 2;
            if (ch & 0x80) idx++;
            ch <<= 1;
            if ((j = idx - intnodes[lev]) >= 0) {
                p = &tree[lev][j];
                if (p == eof_ptr) {
                    /* Reached the END symbol: flush and return */
                    if (outp > outbuff) {
                        int n = (int)(outp - outbuff);
                        if (fd_out >= 0 &&
                            write(fd_out, outbuff, (size_t)n) != n)
                            return -1;
                        remaining -= n;
                    }
                    return (remaining == 0) ? 0 : -1;
                }
                *outp++ = *p;
                if (outp == outbuff + HP_BSIZE) {
                    if (fd_out >= 0 &&
                        write(fd_out, outbuff, (size_t)HP_BSIZE) != HP_BSIZE)
                        return -1;
                    remaining -= HP_BSIZE;
                    outp = outbuff;
                }
                lev = 1;
                idx = 0;
            } else {
                lev++;
                if (lev > maxlev) return -1;
            }
        }
    }
    return -1;
}

/* Globals */

static int      verbose        = 0;
static int      toc_only       = 0; /* -T/-t: list but don't extract */
static int      dflag          = 0; /* -d: restore entire dir subtrees */
static int      hflag          = 0; /* -h: do not restore timestamps */
static int      exit_code      = 0;
static unsigned files_done     = 0;

static int wanted(const char *name, char **nlist)
{
    int len;

    if (!nlist || !*nlist)
        return 1;

    for (; *nlist; nlist++) {
        if (fnmatch(*nlist, name, FNM_PATHNAME) == 0)
            return 1;
        if (dflag) {
            len = (int)strlen(*nlist);
            if (strncmp(*nlist, name, (size_t)len) == 0 &&
                (name[len] == '/' || name[len] == '\0'))
                return 1;
        }
    }
    return 0;
}

static void do_entry(const char *name,
                     unsigned long mode,
                     unsigned long uid,
                     unsigned long gid,
                     unsigned long size,
                     unsigned long atime,
                     unsigned long mtime,
                     unsigned long nlink,
                     unsigned long ino,
                     unsigned long devmaj,
                     unsigned long devmin,
                     unsigned long rdevmaj,
                     unsigned long rdevmin,
                     int is_symlink,
                     unsigned long aclsize,
                     unsigned long pclsize,
                     int is_packed,
                     unsigned long dsize)
{
    unsigned long ftype;
    long          data_padded; 
    struct utimbuf ut;
    unsigned char  buf[BSIZE];
    long           remaining;
    int            fd;
    const char    *prev;

    /* Skip ACL + PCL data. We just want the files. */
    if (aclsize + pclsize > 0)
        rbuf_skip((int)wtob((int)(aclsize + pclsize)));

    ftype = mode & 0170000UL;
    /* For packed records the archive holds dsize compressed bytes, not size */
    data_padded = is_packed ? (long)wtob(btow((int)dsize))
                            : (long)wtob(btow((int)size));

    if (toc_only) {
        if (verbose)
            printf("%12lu %s\n", (unsigned long)size, name);
        else
            printf("%s\n", name);
        files_done++;
        rbuf_skip((int)data_padded);
        return;
    }

    /* Hard-link shortcut for multiply-linked non-directories */
    if (nlink > 1 && ftype != 0040000UL) {
        prev = lnk_lookup(ino, devmaj, devmin);
        if (prev) {
            make_parent_dirs(name);
            unlink(name);
            if (link(prev, name) == 0) {
                if (verbose)
                    fprintf(stderr, "x %s (linked to %s)\n", name, prev);
                files_done++;
                rbuf_skip((int)data_padded);
                return;
            }
            /* link() failed; fall through to restore normally */
        } else {
            lnk_insert(ino, devmaj, devmin, name);
        }
    }

    make_parent_dirs(name);

    /* Symbolic link */
    if (is_symlink) {
        char target[PATH_MAX + 1];
        int  tlen = (int)size;

        if (tlen > PATH_MAX) {
            fprintf(stderr, "restore: %s: symlink target too long\n", name);
            exit_code = 1;
            rbuf_skip((int)data_padded);
            return;
        }
        memset(target, 0, sizeof(target));
        rbuf_read((unsigned char *)target, tlen);
        rbuf_skip((int)(data_padded - tlen));
        target[tlen] = '\0';

        unlink(name);
        if (symlink(target, name) < 0) {
            fprintf(stderr, "restore: symlink %s -> %s: %s\n",
                    name, target, strerror(errno));
            exit_code = 1;
        } else {
            lchown(name, (uid_t)uid, (gid_t)gid);
            if (verbose)
                fprintf(stderr, "x %s -> %s\n", name, target);
            files_done++;
        }
        return;
    }

    /* Directory */
    if (ftype == 0040000UL) {
        struct stat sb;
        if (stat(name, &sb) < 0) {
            if (mkdir(name, (mode_t)0777) < 0 && errno != EEXIST) {
                fprintf(stderr, "restore: mkdir %s: %s\n",
                        name, strerror(errno));
                exit_code = 1;
                return;
            }
        }
        chmod(name, (mode_t)(mode & 07777UL));
        chown(name, (uid_t)uid, (gid_t)gid);
        if (!hflag) {
            ut.actime  = (time_t)atime;
            ut.modtime = (time_t)mtime;
            utime(name, &ut);
        }
        if (verbose)
            fprintf(stderr, "x %s/\n", name);
        files_done++;
        return; /* directories carry no data in by-name archives */
    }

    /* Regular file */
    if (ftype == 0100000UL) {
        fd = open(name, O_WRONLY | O_CREAT | O_TRUNC, (mode_t)0600);
        if (fd < 0) {
            fprintf(stderr, "restore: cannot create %s: %s\n",
                    name, strerror(errno));
            exit_code = 1;
            rbuf_skip((int)data_padded);
            return;
        }
        fchmod(fd, (mode_t)(mode & 07777UL));
        fchown(fd, (uid_t)uid, (gid_t)gid);

        if (is_packed) {
            /* Read compressed bytes then decompress */
            unsigned char *comp = NULL;
            int pad = (int)(data_padded - (long)dsize);
            if (dsize > 0)
                comp = (unsigned char *)malloc((size_t)dsize);
            if (comp) {
                rbuf_read(comp, (int)dsize);
                if (pad > 0)
                    rbuf_skip(pad);
                if (huffman_unpack(comp, (long)dsize, fd, (long)size) != 0) {
                    fprintf(stderr, "restore: unpack error: %s\n", name);
                    exit_code = 1;
                }
                free(comp);
            } else {
                rbuf_skip((int)data_padded);
            }
        } else {
            remaining = (long)size;
            while (remaining > 0) {
                int want = (remaining < (long)BSIZE) ? (int)remaining : BSIZE;
                rbuf_read(buf, want);
                if (write(fd, buf, (size_t)want) != want) {
                    fprintf(stderr, "restore: write %s: %s\n",
                            name, strerror(errno));
                    exit_code = 1;
                    break;
                }
                remaining -= want;
            }
            /* Discard dword-alignment padding after file data */
            {
                int pad = (int)(data_padded - (long)size);
                if (remaining < 0)
                    pad += (int)(-remaining);
                if (pad > 0)
                    rbuf_skip(pad);
            }
        }
        close(fd);

        if (!hflag) {
            ut.actime  = (time_t)atime;
            ut.modtime = (time_t)mtime;
            utime(name, &ut);
        }
        if (verbose)
            fprintf(stderr, "x %12lu %s\n", (unsigned long)size, name);
        files_done++;
        return;
    }

    /* Special files */
    {
        dev_t rdev = makedev((unsigned int)rdevmaj, (unsigned int)rdevmin);
        unlink(name);
        if (mknod(name, (mode_t)mode, rdev) < 0) {
            fprintf(stderr, "restore: mknod %s: %s\n",
                    name, strerror(errno));
            exit_code = 1;
        } else {
            chown(name, (uid_t)uid, (gid_t)gid);
            if (verbose)
                fprintf(stderr, "x %s\n", name);
            files_done++;
        }
    }
}

 /* Record layout (all fields little-endian):
 *   Byte 0:    len      - total record length in 8-byte dwords
 *   Byte 1:    type     - FS_* record type
 *   Bytes 2-3: magic    - must equal MAGIC (60011)
 *   Bytes 4-5: checksum
 *   Bytes 6+:  type-specific fields
 */
static int process_record(char **nlist)
{
    unsigned char  hdr8[8];
    unsigned int   type;
    unsigned int   total_dwords;

    if (!rbuf_read(hdr8, 8))
        return 0; /* EOF */

    total_dwords = (unsigned int)hdr8[0];
    type         = (unsigned int)hdr8[1];

    {
        unsigned int rec_magic = rd_le16(hdr8 + 2);
        if (rec_magic != MAGIC && rec_magic != PACKED_MAGIC) {
            fprintf(stderr, "restore: bad magic number, archive may be corrupt\n");
            exit_code = 1;
            return 0;
        }
    }

    switch (type) {

    /* FS_VOLUME: volume header (9 dwords = 72 bytes) */
    case FS_VOLUME: {
        unsigned char rest[64]; /* bytes 8..71 */
        unsigned long incno;

        rbuf_read(rest, 64);
        incno = rd_le16(rest + 60); /* hdr offset 68 */

        if (verbose) {
            time_t t;
            char  *ts;
            t  = (time_t)rd_le32(rest + 0); /* hdr offset 8 = date */
            ts = ctime(&t);
            if (ts)
                ts[24] = '\0';
            fprintf(stderr, "restore: volume %lu, date: %s, user: %.16s\n",
                    (unsigned long)rd_le16(hdr8 + 6), /* volnum */
                    ts ? ts : "?",
                    (char *)(rest + 44));              /* user at hdr offset 52 */
        }

        if (incno != BYNAME && incno != 0) {
            fprintf(stderr,
                    "restore: warning: archive incno %lu is not BYNAME (%d)\n",
                    incno, BYNAME);
        }
        break;
    }

    case FS_END:
        if (total_dwords > 1)
            rbuf_skip((int)wtob((int)total_dwords - 1));
        return 0;

    case FS_VOLEND:
        if (total_dwords > 1)
            rbuf_skip((int)wtob((int)total_dwords - 1));
        return 1;

    /* skipping these. They are inode stuff we don't support */
    case FS_BITS:
    case FS_CLRI:
    case FS_FINDEX:
    case FS_DS:
    case FS_DINODE:
    case FS_OINODE:
    case FS_ONAME:
    default:
        if (total_dwords > 1)
            rbuf_skip((int)wtob((int)total_dwords - 1));
        break;

    /* FS_NAME_X: Version 3 by-name file record */
    case FS_NAME_X: {
        unsigned char  fixed[56]; /* bytes 8..63 of the fixed header */
        char           name[PATH_MAX + 1];
        unsigned long  nlink, ino, mode, uid, gid, size;
        unsigned long  atime, mtime, ctime;
        unsigned long  devmaj, devmin, rdevmaj, rdevmin;
        unsigned long  dsize;
        int            name_bytes;
        int            is_symlink;
        int            is_packed;
        unsigned long  aclsize, pclsize;

        /* Bytes 0..7 are in hdr8; bytes 8..63 are the rest of the fixed part */
        rbuf_read(fixed, 56);

        /*
         * hdr8[6..7] = nlink (LE16) - first type-specific field
         * fixed[0..3]  = ino   (LE32) at hdr offset 8
         * fixed[4..7]  = mode  (LE32) at hdr offset 12
         * fixed[8..11] = uid   (LE32) at hdr offset 16
         * fixed[12..15]= gid   (LE32) at hdr offset 20
         * fixed[16..19]= size  (LE32) at hdr offset 24
         * fixed[20..23]= atime (LE32) at hdr offset 28
         * fixed[24..27]= mtime (LE32) at hdr offset 32
         * fixed[28..31]= ctime (LE32) at hdr offset 36
         * fixed[32..35]= devmaj(LE32) at hdr offset 40
         * fixed[36..39]= devmin(LE32) at hdr offset 44
         * fixed[40..43]= rdevmaj(LE32) at hdr offset 48
         * fixed[44..47]= rdevmin(LE32) at hdr offset 52
         * fixed[48..51]= dsize (LE32) at hdr offset 56 (unused here)
         * fixed[52..55]= padding
         */
        /* Is this record compressed? */
        is_packed = (rd_le16(hdr8 + 2) == PACKED_MAGIC) ? 1 : 0;

        nlink   = rd_le16(hdr8  +  6);
        ino     = rd_le32(fixed +  0);
        mode    = rd_le32(fixed +  4);
        uid     = rd_le32(fixed +  8);
        gid     = rd_le32(fixed + 12);
        size    = rd_le32(fixed + 16);  /* original (uncompressed) size */
        atime   = rd_le32(fixed + 20);
        mtime   = rd_le32(fixed + 24);
        ctime   = rd_le32(fixed + 28);
        devmaj  = rd_le32(fixed + 32);
        devmin  = rd_le32(fixed + 36);
        rdevmaj = rd_le32(fixed + 40);
        rdevmin = rd_le32(fixed + 44);
        dsize   = rd_le32(fixed + 48);  /* disk size: compressed when packed */
        (void)ctime;

        /*
         * Variable-length filename field:
         *   total_dwords = HDR_NAMEX_DWORDS + name_dwords
         *   where name_dwords = btow(strlen(name)+1), padded to dword
         */
        name_bytes = (int)wtob((int)total_dwords - HDR_NAMEX_DWORDS);
        if (name_bytes < 0) name_bytes = 0;

        memset(name, 0, sizeof(name));
        if (name_bytes > 0) {
            int read_bytes = name_bytes;
            if (read_bytes > PATH_MAX) {
                /* name longer than PATH_MAX: read all but truncate */
                rbuf_read((unsigned char *)name, PATH_MAX);
                rbuf_skip(read_bytes - PATH_MAX);
            } else {
                rbuf_read((unsigned char *)name, read_bytes);
            }
        }
        name[PATH_MAX] = '\0';

        is_symlink = ((mode & 0170000UL) == 0120000UL);

        /* Security record: 8 bytes (aclsize LE32 + pclsize LE32) */
        /* Written for all file types except symlinks               */
        aclsize = pclsize = 0;
        if (!is_symlink) {
            unsigned char sac[8];
            rbuf_read(sac, 8);
            /* sac_rec fields are in dwords per dumprestor.h */
            aclsize = rd_le32(sac + 0);
            pclsize = rd_le32(sac + 4);
        }

        /* Skip stuff we don't need */
        if (!toc_only && !wanted(name, nlist)) {
            long data_padded = is_packed ? (long)wtob(btow((int)dsize))
                                         : (long)wtob(btow((int)size));
            if (aclsize + pclsize > 0)
                rbuf_skip((int)wtob((int)(aclsize + pclsize)));
            if (data_padded > 0)
                rbuf_skip((int)data_padded);
            break;
        }

        do_entry(name, mode, uid, gid, size, atime, mtime,
                 nlink, ino, devmaj, devmin, rdevmaj, rdevmin,
                 is_symlink, aclsize, pclsize, is_packed, dsize);
        break;
    }

    /* FS_NAME: Version 2 by-name file record (compatibility) */
    case FS_NAME: {
        unsigned char  fixed2[40]; /* bytes 8..47 */
        char           name[PATH_MAX + 1];
        unsigned long  ino, mode, nlink, uid, gid, size;
        unsigned long  atime, mtime, ctime;
        unsigned long  devmaj, devmin, rdevmaj, rdevmin;
        int            name_bytes;
        int            is_symlink;

        /*
         * hdr8[6..7] = ino  (LE16) at hdr offset 6
         * fixed2[0..1]  = mode   (LE16) at hdr offset 8
         * fixed2[2..3]  = nlink  (LE16) at hdr offset 10
         * fixed2[4..5]  = uid    (LE16) at hdr offset 12
         * fixed2[6..7]  = gid    (LE16) at hdr offset 14
         * fixed2[8..11] = size   (LE32) at hdr offset 16
         * fixed2[12..15]= atime  (LE32) at hdr offset 20
         * fixed2[16..19]= mtime  (LE32) at hdr offset 24
         * fixed2[20..23]= ctime  (LE32) at hdr offset 28
         * fixed2[24..25]= devmaj (LE16) at hdr offset 32
         * fixed2[26..27]= devmin (LE16) at hdr offset 34
         * fixed2[28..29]= rdevmaj(LE16) at hdr offset 36
         * fixed2[30..31]= rdevmin(LE16) at hdr offset 38
         * fixed2[32..35]= dsize  (LE32) at hdr offset 40
         * fixed2[36..39]= pad         at hdr offset 44
         */
        rbuf_read(fixed2, 40);

        ino     = rd_le16(hdr8   +  6);
        mode    = rd_le16(fixed2 +  0);
        nlink   = rd_le16(fixed2 +  2);
        uid     = rd_le16(fixed2 +  4);
        gid     = rd_le16(fixed2 +  6);
        size    = rd_le32(fixed2 +  8);
        atime   = rd_le32(fixed2 + 12);
        mtime   = rd_le32(fixed2 + 16);
        ctime   = rd_le32(fixed2 + 20);
        devmaj  = rd_le16(fixed2 + 24);
        devmin  = rd_le16(fixed2 + 26);
        rdevmaj = rd_le16(fixed2 + 28);
        rdevmin = rd_le16(fixed2 + 30);
        (void)ctime;

        /* Variable-length filename: (total_dwords - 6) dwords */
        name_bytes = (int)wtob((int)total_dwords - HDR_NAME_DWORDS);
        if (name_bytes < 0) name_bytes = 0;

        memset(name, 0, sizeof(name));
        if (name_bytes > 0) {
            int read_bytes = name_bytes;
            if (read_bytes > PATH_MAX) {
                rbuf_read((unsigned char *)name, PATH_MAX);
                rbuf_skip(read_bytes - PATH_MAX);
            } else {
                rbuf_read((unsigned char *)name, read_bytes);
            }
        }
        name[PATH_MAX] = '\0';

        is_symlink = ((mode & 0170000UL) == 0120000UL);

        if (!toc_only && !wanted(name, nlist)) {
            long data_padded = (long)wtob(btow((int)size));
            if (data_padded > 0)
                rbuf_skip((int)data_padded);
            break;
        }

        /* FS_NAME has no security record and no packing support */
        do_entry(name, (unsigned long)mode, uid, gid, size,
                 atime, mtime, nlink, ino, devmaj, devmin,
                 rdevmaj, rdevmin, is_symlink, 0UL, 0UL, 0, size);
        break;
    }

    } 
    return 1;
}

static void usage(void)
{
    fprintf(stderr, "Usage:\n");
    fprintf(stderr, "  restore -x [-dhqvA] [-f device] [-b blocks]");
    fprintf(stderr, " [-Z file] [file ...]\n");
    fprintf(stderr, "  restore -r [-dhqvA] [-f device] [-b blocks]");
    fprintf(stderr, " [-Z file] [file ...]\n");
    fprintf(stderr, "  restore -T|-t [-qv]  [-f device] [-b blocks]\n");
    fprintf(stderr, "  -x         extract named files (default: all)\n");
    fprintf(stderr, "  -r         restore whole archive; implies -d\n");
    fprintf(stderr, "  -T         table of contents with file sizes\n");
    fprintf(stderr, "  -t         table of contents (names only)\n");
    fprintf(stderr, "  -f device  input archive file (default: stdin)\n");
    fprintf(stderr, "  -b blocks  cluster size in 512-byte blocks (default: %d)\n",
            DEF_CLUSTER);
    fprintf(stderr, "  -d         restore entire subtrees of listed directories\n");
    fprintf(stderr, "  -h         do not restore file timestamps\n");
    fprintf(stderr, "  -q         quiet; assume first volume is ready\n");
    fprintf(stderr, "  -v         verbose\n");
    fprintf(stderr, "  -A         restore busy files (accepted)\n");
    fprintf(stderr, "  -Z file    read list of files to restore from file\n");
    exit(2);
}

int main(int argc, char *argv[])
{
    int    c;
    int    cluster = DEF_CLUSTER;
    char   medium[PATH_MAX + 1];
    char   command = '\0';
    char **nlist;
    char **zlist = NULL;    /* file list from -Z file */
    int    zcount = 0;

    strcpy(medium, "-");

    while ((c = getopt(argc, argv, "xrTtf:b:vqdhAYpZ:X:Sc")) != -1) {
        switch (c) {
        case 'r':
            dflag++;            /* -r implies -d, same as AIX */
            /* FALLTHROUGH */
        case 'x':
            if (command != '\0' && command != c) {
                fprintf(stderr,
                        "restore: option -%c conflicts with -%c\n",
                        c, command);
                usage();
            }
            command = c;
            break;
        case 'T':
            toc_only++;
            verbose++;
            /* FALLTHROUGH */
        case 't':
            if (command != '\0' && command != c) {
                fprintf(stderr,
                        "restore: option -%c conflicts with -%c\n",
                        c, command);
                usage();
            }
            command = c;
            break;
        case 'f':
            strncpy(medium, optarg, PATH_MAX);
            medium[PATH_MAX] = '\0';
            break;
        case 'b':
            cluster = atoi(optarg);
            break;
        case 'v':
            verbose++;
            break;
        case 'q':
            break;  /* quiet: suppress prompts; in AIX also means "assume ready" */
        case 'd':
            dflag++;
            break;
        case 'h':
            hflag++;
            break;
        case 'A':
            break;  /* restore busy files: noop */
        case 'Y':
        case 'p':
            break;  /* tape  stuff - ignored */
        case 'S':
            break;  /* tape  stuff - ignored */
        case 'X':
            break;  /* tape  stuff - ignored */
        case 'Z': {
            /* Read list of filenames to restore from a file */
            FILE *zf;
            char  line[PATH_MAX + 1];
            int   n;
            char **tmp;

            zf = fopen(optarg, "r");
            if (!zf) {
                fprintf(stderr, "restore: cannot open file list %s: %s\n",
                        optarg, strerror(errno));
                exit(2);
            }
            /* Count lines first */
            n = 0;
            while (fgets(line, (int)sizeof(line), zf))
                n++;
            rewind(zf);

            tmp = (char **)malloc((size_t)(n + 1) * sizeof(char *));
            if (!tmp) {
                fclose(zf);
                fprintf(stderr, "restore: out of memory\n");
                exit(2);
            }
            zcount = 0;
            while (fgets(line, (int)sizeof(line), zf)) {
                int len = (int)strlen(line);
                char *entry;
                if (len > 0 && line[len - 1] == '\n')
                    line[--len] = '\0';
                if (len == 0)
                    continue;
                entry = (char *)malloc((size_t)(len + 1));
                if (entry) {
                    strcpy(entry, line);
                    tmp[zcount++] = entry;
                }
            }
            tmp[zcount] = NULL;
            fclose(zf);
            zlist = tmp;
            break;
        }
        default:
            usage();
        }
    }

    /* Default command is 'r' (restore all) when none specified, matching AIX */
    if (command == '\0')
        command = 'r';

    /* -t/-T are TOC modes; -h only valid with -x/-r */
    if (hflag && command != 'x' && command != 'r')
        usage();

    if (cluster < 1)
        cluster = DEF_CLUSTER;

    /* Build file list: -Z takes precedence over command-line arguments */
    if (zlist) {
        nlist = (zcount > 0) ? zlist : NULL;
    } else {
        nlist = (!toc_only && argv[optind]) ? &argv[optind] : NULL;
    }

    /* Open input archive */
    if (strcmp(medium, "-") == 0) {
        in_fd = STDIN_FILENO;
    } else {
        in_fd = open(medium, O_RDONLY);
        if (in_fd < 0) {
            fprintf(stderr, "restore: cannot open %s: %s\n",
                    medium, strerror(errno));
            exit(2);
        }
    }

    rbuf_init(cluster);

    while (process_record(nlist))
        ;

    if (in_fd != STDIN_FILENO)
        close(in_fd);

    if (verbose) {
        if (toc_only)
            fprintf(stderr, "    files archived: %u\n", files_done);
        else
            fprintf(stderr, "    files restored: %u\n", files_done);
    }

    return exit_code;
}
