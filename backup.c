/*
 * backup.c - Create AIX backup-format archives by name
 *
 * Implements backup -i (by-name) functionality from AIX backup(8).
 * Writes Version 3 (FS_NAME_X) archive.
 * Compatible with AIX restore(8) and the restore program in this package.
 *
 * Usage: backup -i [-f device] [-b blocks] [-v] [-q] [-p]
 *   Reads filenames (one per line) from stdin, writes archive to device.
 *   Default device: - (stdout)
 *   Default cluster size: 100 blocks (51200 bytes)
 *   -p: pack(1) compression (PACKED_MAGIC records)
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <time.h>
#include <errno.h>
#include <pwd.h>
#include <limits.h>

#if defined(__linux__) || defined(__SVR4)
# include <sys/sysmacros.h>
#endif

#ifndef major
# ifdef _AIX
#  include <sys/sysmacros.h>
# else
#  define major(x) (((unsigned long)(x) >> 8) & 0xFFUL)
#  define minor(x) ((unsigned long)(x) & 0xFFUL)
# endif
#endif

#ifndef S_ISSOCK
# define S_ISSOCK(m) 0
#endif

#ifndef PATH_MAX
# define PATH_MAX 1024
#endif

/* Archive format constants the backup file format manual */
#define BPW          8         /* bytes per dword */
#define MAGIC        60011U    /* 0xEA6B - archive magic number */
#define PACKED_MAGIC 60012U    /* 0xEA6C - Huffman-packed record magic */
#define BYNAME       100       /* incno value for by-name archives */
#define DEF_CLUSTER  100       /* default cluster size in 512-byte blocks */
#define SIZSTR       16        /* fixed string field length in volume header */
#define BSIZE        1024      /* data I/O block size */

/* Record type codes */
#define FS_VOLUME    0
#define FS_END       7
#define FS_NAME      9         /* Version 2: 16-bit inode/uid/gid fields */
#define FS_NAME_X    11        /* Version 3: 32-bit fields, security headers */

/* Fixed header sizes in dwords (8 bytes each) */
#define HDR_VOLUME_DWORDS   9  /* 72 bytes */
#define HDR_NAMEX_DWORDS    8  /* 64 bytes (excludes filename and padding) */
#define HDR_END_DWORDS      1  /* 8 bytes */

/* btow: bytes -> dwords (round up); wtob: dwords -> bytes */
#define btow(x)  (((x) + 7) >> 3)
#define wtob(x)  ((x) << 3)

static void le16(unsigned char *b, unsigned int v)
{
    b[0] = (unsigned char)(v & 0xFFu);
    b[1] = (unsigned char)((v >> 8) & 0xFFu);
}

static void le32(unsigned char *b, unsigned long v)
{
    b[0] = (unsigned char)(v & 0xFFuL);
    b[1] = (unsigned char)((v >> 8)  & 0xFFuL);
    b[2] = (unsigned char)((v >> 16) & 0xFFuL);
    b[3] = (unsigned char)((v >> 24) & 0xFFuL);
}

static unsigned short csum(const unsigned char *buf, int nbytes)
{
    unsigned int sum = 0;
    int i;
    unsigned int c;
    for (i = 0; i < nbytes; i++) {
        c = (unsigned int)buf[i];
        sum += c << (c & 7u);
    }
    return (unsigned short)sum;
}

/* ==================================================================  */
/* Huffman compression (-p flag)                                       */
/*                                                                     */
/* (pack(1) compatible format).                                        */
/* Dictionary layout written to the compressed stream:                 */
/*   Byte 0:           maxlev                                          */
/*   Bytes 1..maxlev-1: levcount[1..maxlev-1]                          */
/*   Byte maxlev:       levcount[maxlev]-2  (decoder adds 2 back)      */
/*   Next diffbytes:    char codes at each level, level 1..maxlev,     */
/*                      only symbols 0..255 (END=256 omitted)          */
/*   Then bit stream:   Huffman-encoded data, terminated by END code   */
/* ==================================================================  */

#define HP_END     256
#define HP_SHIFT   32           /* bits in a code word */
#define HP_MAXLEV  32           /* max Huffman tree depth */
#define HP_BYTE    8
#define HP_MASK    0377U
#define HP_HPACKED 0x1E1EU      /* pack(1) .z file header — skip packing */

static unsigned long hp_count[HP_END + 1];

static int  hp_n;
static int  hp_lastnode;
static int  hp_parent[2 * HP_END + 2];

struct hp_heap_ent { unsigned long count; int node; };
static struct hp_heap_ent hp_heap[HP_END + 3];

static unsigned long hp_bits[HP_END + 1];
static unsigned long hp_inc;
static unsigned long hp_mask_g;
static char          hp_length[HP_END + 1];   /* tree depth per symbol */

static int    hp_maxlev;
static int    hp_levcount[HP_MAXLEV + 1];
static int    hp_diffbytes;

static unsigned char *hp_infile;
static unsigned long  hp_filesz;

static unsigned long  hp_outsize;

static void hp_heapify(int i)
{
    int k, lastpar;
    struct hp_heap_ent tmp;
    tmp = hp_heap[i];
    lastpar = hp_n / 2;
    while (i <= lastpar) {
        k = 2 * i;
        if (k < hp_n && hp_heap[k].count > hp_heap[k + 1].count)
            k++;
        if (tmp.count <= hp_heap[k].count)
            break;
        hp_heap[i] = hp_heap[k];
        i = k;
    }
    hp_heap[i] = tmp;
}

/* --- build Huffman tree and code tables ------------------------------ */
/*
 * Returns 1 if compression is worthwhile and tables are ready.
 * Returns 0 if the file should not be compressed.
 */
static int hp_mkpackcode(void)
{
    int c, i, p;
    unsigned long bitsout;
    unsigned long insize;

    /* Count character frequencies */
    {
        const unsigned char *cp = hp_infile;
        unsigned long k;
        for (i = 0; i <= HP_END; i++)
            hp_count[i] = 0;
        for (k = 0; k < hp_filesz; k++)
            hp_count[cp[k] & HP_MASK]++;
    }

    /* Build initial heap: END symbol (weight 0) plus all occurring bytes */
    hp_diffbytes = 0;
    insize       = 0;
    hp_count[HP_END] = 0;
    hp_parent[HP_END] = 0;
    hp_heap[1].count = 0;
    hp_heap[1].node  = HP_END;
    hp_n = 1;
    for (i = 0; i < HP_END; i++) {
        hp_parent[i] = 0;
        if (hp_count[i] > 0) {
            hp_diffbytes++;
            insize += hp_count[i];
            hp_n++;
            hp_heap[hp_n].count = hp_count[i];
            hp_heap[hp_n].node  = i;
        }
    }
    if (hp_diffbytes == 0)
        return 0;

    for (i = hp_n / 2; i >= 1; i--)
        hp_heapify(i);

    /* Build Huffman tree by merging the two smallest nodes */
    hp_lastnode = HP_END;
    while (hp_n > 1) {
        hp_parent[hp_heap[1].node] = ++hp_lastnode;
        hp_inc = hp_heap[1].count;
        hp_heap[1] = hp_heap[hp_n--];
        hp_heapify(1);
        hp_parent[hp_heap[1].node] = hp_lastnode;
        hp_heap[1].node  = hp_lastnode;
        hp_heap[1].count += hp_inc;
        hp_heapify(1);
    }
    hp_parent[hp_lastnode] = 0;

    /* Compute code lengths (depth in tree) and level statistics */
    bitsout = 0;
    hp_maxlev = 0;
    for (i = 1; i <= HP_MAXLEV; i++)
        hp_levcount[i] = 0;
    for (i = 0; i <= HP_END; i++) {
        c = 0;
        for (p = hp_parent[i]; p != 0; p = hp_parent[p])
            c++;
        hp_levcount[c]++;
        hp_length[i] = (char)c;
        if (c > hp_maxlev)
            hp_maxlev = c;
        bitsout += (unsigned long)c * hp_count[i];
    }
    /* Account for the single END terminator symbol */
    bitsout += (unsigned long)(unsigned char)hp_length[HP_END];

    if (hp_maxlev > HP_MAXLEV)
        return 0;

    hp_outsize = ((bitsout + 7) >> 3) + 1
                 + (unsigned long)hp_maxlev
                 + (unsigned long)hp_diffbytes;

    /* Don't compress if it doesn't save at least one BSIZE block */
    if ((insize + BSIZE - 1) / BSIZE <= (hp_outsize + BSIZE - 1) / BSIZE)
        return 0;

    /* Assign bit patterns: END=256 iterates last so it gets the last code
       at its level, which is the sentinel the decoder uses to detect EOF */
    hp_inc    = 1UL << (HP_SHIFT - hp_maxlev);
    hp_mask_g = 0;
    for (i = hp_maxlev; i > 0; i--) {
        for (c = 0; c <= HP_END; c++) {
            if ((int)(unsigned char)hp_length[c] == i) {
                hp_bits[c]  = hp_mask_g;
                hp_mask_g  += hp_inc;
            }
        }
        hp_mask_g &= ~hp_inc;
        hp_inc    <<= 1;
    }

    return 1;
}

/* --- initpack -------------------------------------------------------- */
/*
 * Read the file into memory and build the Huffman code tables.
 * Returns 1 if compression is beneficial; *out_size set to packed size.
 * Returns 0 if the file should not be compressed.
 * fd is positioned at the start of the file; filesz is the stat size.
 */
static int hp_initpack(int fd, long filesz, long *out_size)
{
    unsigned long left;
    unsigned char *p;

    *out_size = 0;
    hp_infile = NULL;

    if (filesz <= 0)
        return 0;

    hp_filesz = (unsigned long)filesz;
    hp_infile = (unsigned char *)malloc((size_t)hp_filesz);
    if (!hp_infile)
        return 0;

    left = hp_filesz;
    p    = hp_infile;
    while (left > 0) {
        int chunk = (left > (unsigned long)BSIZE) ? BSIZE : (int)left;
        int got   = (int)read(fd, p, (size_t)chunk);
        if (got <= 0) {
            free(hp_infile);
            hp_infile = NULL;
            return 0;
        }
        p    += got;
        left -= (unsigned long)got;
    }

    /* Skip already-packed pack(1) .z files */
    if (hp_filesz >= 2) {
        unsigned int h = (unsigned int)hp_infile[0]
                       | ((unsigned int)hp_infile[1] << 8);
        if (h == HP_HPACKED) {
            free(hp_infile);
            hp_infile = NULL;
            return 0;
        }
    }

    if (!hp_mkpackcode()) {
        free(hp_infile);
        hp_infile = NULL;
        return 0;
    }

    *out_size = (long)hp_outsize;
    return 1;
}

/* Free the in-memory file copy */
static void hp_endpack(void)
{
    if (hp_infile) {
        free(hp_infile);
        hp_infile = NULL;
    }
}

/* --- encode ---------------------------------------------------------- */
/*
 * Write dictionary + Huffman bit stream to outbuf.
 * outbuf must be at least hp_outsize bytes.
 * Returns actual bytes written (should equal hp_outsize).
 */
static long hp_encode(unsigned char *outbuf)
{
    unsigned char      *outp = outbuf;
    const unsigned char *inp = hp_infile;
    unsigned long       mask;
    int                 bitsleft;
    unsigned long       k;
    int                 c, i;

    /* Dictionary: maxlev, then level counts, then chars per level */
    *outp++ = (unsigned char)hp_maxlev;
    for (i = 1; i < hp_maxlev; i++)
        *outp++ = (unsigned char)hp_levcount[i];
    *outp++ = (unsigned char)(hp_levcount[hp_maxlev] - 2);

    for (i = 1; i <= hp_maxlev; i++)
        for (c = 0; c < HP_END; c++)     /* HP_END=256 excluded */
            if ((int)(unsigned char)hp_length[c] == i)
                *outp++ = (unsigned char)c;

    /* Bit stream: encode data bytes, then END terminator */
    bitsleft = HP_BYTE;
    for (k = 0; k <= hp_filesz; k++) {
        c = (k == hp_filesz) ? HP_END : (int)(inp[k] & HP_MASK);

        mask = hp_bits[c];
        if (bitsleft == HP_BYTE)
            *outp = 0;
        *outp |= (unsigned char)((mask >> (HP_SHIFT - bitsleft)) & HP_MASK);
        mask <<= bitsleft;
        bitsleft -= (int)(unsigned char)hp_length[c];
        while (bitsleft < 0) {
            outp++;
            *outp     = (unsigned char)((mask >> (HP_SHIFT - HP_BYTE)) & HP_MASK);
            bitsleft += HP_BYTE;
            mask    <<= HP_BYTE;
        }
    }
    if (bitsleft < HP_BYTE)
        outp++;

    return (long)(outp - outbuf);
}

static unsigned char *wbuf;
static int            wbuf_cap;   /* cluster size in bytes = cluster * 512 */
static int            wbuf_pos;   /* bytes currently buffered */
static int            out_fd;

static void wbuf_init(int cluster)
{
    wbuf_cap = cluster * 512;
    wbuf = (unsigned char *)malloc((size_t)wbuf_cap);
    if (!wbuf) {
        fprintf(stderr, "backup: malloc: out of memory\n");
        exit(2);
    }
    wbuf_pos = 0;
}

static void wbuf_flush(void)
{
    int written;
    int n;
    if (wbuf_pos == 0) return;
    /* Pad to full cluster with zeros */
    if (wbuf_pos < wbuf_cap)
        memset(wbuf + wbuf_pos, 0, (size_t)(wbuf_cap - wbuf_pos));
    written = 0;
    while (written < wbuf_cap) {
        n = write(out_fd, wbuf + written, (size_t)(wbuf_cap - written));
        if (n <= 0) {
            perror("backup: write");
            exit(2);
        }
        written += n;
    }
    wbuf_pos = 0;
}

static void wbuf_append(const unsigned char *data, int n)
{
    const unsigned char *p = data;
    int left = n;
    while (left > 0) {
        int avail = wbuf_cap - wbuf_pos;
        int take  = (left < avail) ? left : avail;
        memcpy(wbuf + wbuf_pos, p, (size_t)take);
        wbuf_pos += take;
        p        += take;
        left     -= take;
        if (wbuf_pos == wbuf_cap)
            wbuf_flush();
    }
}

static void wbuf_zeros(int n)
{
    unsigned char z = 0;
    int i;
    for (i = 0; i < n; i++)
        wbuf_append(&z, 1);
}

static void wbuf_append_padded(const unsigned char *data, int nbytes)
{
    int padded = wtob(btow(nbytes));
    int npad   = padded - nbytes;
    wbuf_append(data, nbytes);
    if (npad > 0)
        wbuf_zeros(npad);
}

/* --- Globals  --- */
static int  verbose   = 0;
static int  pflag     = 0;
static int  exit_code = 0;
static char medium[PATH_MAX + 1];

static void write_volume_hdr(time_t now)
{
    unsigned char  buf[72];
    unsigned short cs;
    struct passwd *pw;
    const char    *user = "unknown";

    pw = getpwuid(getuid());
    if (pw && pw->pw_name)
        user = pw->pw_name;

    memset(buf, 0, 72);
    buf[0] = (unsigned char)HDR_VOLUME_DWORDS;
    buf[1] = (unsigned char)FS_VOLUME;
    le16(buf + 2, MAGIC);
    /* buf[4..5] = checksum (zero until computed) */
    le16(buf + 6, 1u);                       /* volnum = 1 */
    le32(buf + 8,  (unsigned long)now);      /* date */
    le32(buf + 12, (unsigned long)now);      /* dumpdate */
    le32(buf + 16, 0x7FFFFFFFuL);            /* numwds = MAXINT */
    strncpy((char *)buf + 20, "by name", SIZSTR - 1);
    strncpy((char *)buf + 36, "by name", SIZSTR - 1);
    strncpy((char *)buf + 52, user,      SIZSTR - 1);
    le16(buf + 68, (unsigned int)BYNAME); /* incno */
    /* buf[70..71] = pad = 0 */

    cs = csum(buf, 72);
    le16(buf + 4, (unsigned int)cs);

    wbuf_append(buf, 72);
}

static void write_end_hdr(void)
{
    unsigned char  buf[8];
    unsigned short cs;

    memset(buf, 0, 8);
    buf[0] = (unsigned char)HDR_END_DWORDS;
    buf[1] = (unsigned char)FS_END;
    le16(buf + 2, MAGIC);
    /* buf[4..5] = checksum */
    /* buf[6..7] = pad = 0 */

    cs = csum(buf, 8);
    le16(buf + 4, (unsigned int)cs);

    wbuf_append(buf, 8);
}

/*
 * Write FS_NAME_X header + filename + sac_rec.
 *
 * size:      original file size (reported to restore for allocation)
 * dsize:     data size that follows this header in the archive
 *            (= compressed size when packed, = size otherwise)
 * is_symlink: 1 for symbolic links (no sac_rec written)
 * packed:    1 when data is Huffman-compressed (PACKED_MAGIC in header)
 */
static void write_namex_hdr(const char *name, const struct stat *sb,
                             long size, long dsize,
                             int is_symlink, int packed)
{
    unsigned char  hdr[64];
    unsigned short cs;
    unsigned short magic = packed ? (unsigned short)PACKED_MAGIC
                                  : (unsigned short)MAGIC;
    int            namelen = (int)strlen(name) + 1; /* including NUL */
    int            nlen    = btow(namelen);           /* dwords for name */
    int            npad    = wtob(nlen) - namelen;    /* zero padding */
    unsigned char  sac[8];

    memset(hdr, 0, 64);
    hdr[0] = (unsigned char)(HDR_NAMEX_DWORDS + nlen); /* total dwords */
    hdr[1] = (unsigned char)FS_NAME_X;
    le16(hdr + 2,  (unsigned int)magic);
    /* hdr[4..5] = checksum (zero until computed) */
    le16(hdr + 6,  (unsigned int)sb->st_nlink);
    le32(hdr + 8,  (unsigned long)sb->st_ino);
    le32(hdr + 12, (unsigned long)sb->st_mode);
    le32(hdr + 16, (unsigned long)sb->st_uid);
    le32(hdr + 20, (unsigned long)sb->st_gid);
    le32(hdr + 24, (unsigned long)size);             /* original size */
    le32(hdr + 28, (unsigned long)sb->st_atime);
    le32(hdr + 32, (unsigned long)sb->st_mtime);
    le32(hdr + 36, (unsigned long)sb->st_ctime);
    le32(hdr + 40, (unsigned long)major(sb->st_dev));
    le32(hdr + 44, (unsigned long)minor(sb->st_dev));
    le32(hdr + 48, (unsigned long)major(sb->st_rdev));
    le32(hdr + 52, (unsigned long)minor(sb->st_rdev));
    le32(hdr + 56, (unsigned long)dsize);            /* disk size (compressed or original) */
    /* hdr[60..63] = pad = 0 */

    cs  = csum(hdr, 64);
    cs += csum((const unsigned char *)name, namelen);
    le16(hdr + 4, (unsigned int)cs);

    wbuf_append(hdr, 64);

    wbuf_append((const unsigned char *)name, namelen);
    if (npad > 0)
        wbuf_zeros(npad);

    if (!is_symlink) {
        memset(sac, 0, 8);
        wbuf_append(sac, 8);
    }
}

static void process_file(const char *path)
{
    struct stat     sb;
    char            linkbuf[PATH_MAX + 1];
    int             linklen;
    int             fd;
    unsigned char   databuf[BSIZE];
    long            size;
    long            remaining;
    int             is_symlink, is_dir, is_reg;
    int             is_packed;
    long            packed_sz;
    unsigned char  *pack_buf;

    if (lstat(path, &sb) < 0) {
        fprintf(stderr, "backup: cannot stat %s: %s\n", path, strerror(errno));
        exit_code = 1;
        return;
    }

    is_symlink = S_ISLNK(sb.st_mode);
    is_dir     = S_ISDIR(sb.st_mode);
    is_reg     = S_ISREG(sb.st_mode);

    if (S_ISSOCK(sb.st_mode)) {
        fprintf(stderr, "backup: %s: socket will not be backed up\n", path);
        return;
    }

    if (is_symlink) {
        linklen = (int)readlink(path, linkbuf, PATH_MAX);
        if (linklen < 0) {
            fprintf(stderr, "backup: cannot read symlink %s: %s\n",
                    path, strerror(errno));
            exit_code = 1;
            return;
        }
        linkbuf[linklen] = '\0';
        size = (long)linklen;
        write_namex_hdr(path, &sb, size, size, 1, 0);
        wbuf_append_padded((unsigned char *)linkbuf, (int)size);

    } else if (is_dir) {
        write_namex_hdr(path, &sb, 0L, 0L, 0, 0);

    } else if (is_reg) {
        size      = (long)sb.st_size;
        is_packed = 0;
        packed_sz = size;
        pack_buf  = NULL;

        /* Attempt Huffman compression when -p is set */
        if (pflag && size > 0) {
            fd = open(path, O_RDONLY);
            if (fd >= 0) {
                if (hp_initpack(fd, size, &packed_sz)) {
                    pack_buf = (unsigned char *)malloc((size_t)packed_sz + 8);
                    if (pack_buf) {
                        hp_encode(pack_buf);
                        is_packed = 1;
                    }
                    hp_endpack();
                }
                close(fd);
            }
        }

        write_namex_hdr(path, &sb, size,
                        is_packed ? packed_sz : size,
                        0, is_packed);

        if (is_packed) {
            wbuf_append_padded(pack_buf, (int)packed_sz);
            free(pack_buf);
        } else if (size > 0) {
            fd = open(path, O_RDONLY);
            if (fd < 0) {
                fprintf(stderr, "backup: cannot open %s: %s\n",
                        path, strerror(errno));
                exit_code = 1;
                /* header + sac_rec already written; pad data with zeros */
                wbuf_zeros((int)(wtob(btow(size))));
            } else {
                remaining = size;
                while (remaining > 0) {
                    int want = (remaining < BSIZE) ? (int)remaining : BSIZE;
                    int got  = (int)read(fd, databuf, (size_t)want);
                    if (got < 0) {
                        fprintf(stderr, "backup: read error on %s: %s\n",
                                path, strerror(errno));
                        exit_code = 1;
                        got = 0;
                    }
                    if (got < want)
                        memset(databuf + got, 0, (size_t)(want - got));
                    wbuf_append_padded(databuf, want);
                    remaining -= want;
                }
                close(fd);
            }
        }

    } else {
        /* Special files: char device, block device, FIFO — no data */
        write_namex_hdr(path, &sb, 0L, 0L, 0, 0);
    }

    if (verbose) {
        fprintf(stderr, "a %12ld %s\n", (long)sb.st_size, path);
    }
}

static void usage(void)
{
    fprintf(stderr, "Usage: backup -i [-f device] [-b blocks] [-l blocks]");
    fprintf(stderr, " [-o] [-p] [-q] [-r] [-v] [-e regexp]\n");
    fprintf(stderr, "  -i          backup by name (reads filenames from stdin)\n");
    fprintf(stderr, "  -f device   output archive file (default: stdout)\n");
    fprintf(stderr, "  -b blocks   cluster size in 512-byte blocks (default: %d)\n",
            DEF_CLUSTER);
    fprintf(stderr, "  -l blocks   disk size limit in blocks\n");
    fprintf(stderr, "  -o          write Version 2 (FS_NAME) headers for compatibility\n");
    fprintf(stderr, "  -p          Huffman-compress regular file data\n");
    fprintf(stderr, "  -q          quiet; same as -r\n");
    fprintf(stderr, "  -r          assume first volume is ready\n");
    fprintf(stderr, "  -v          verbose\n");
    fprintf(stderr, "  -e regexp   exclude files from compression\n");
    exit(2);
}

int main(int argc, char *argv[])
{
    int    c;
    int    cluster = DEF_CLUSTER;
    time_t now;
    char   fname[PATH_MAX + 1];

    strcpy(medium, "-");   /* default: stdout */

    while ((c = getopt(argc, argv, "if:b:l:oqrve:pS")) != -1) {
        switch (c) {
        case 'i': break;                /* by-name mode (default, no-op) */
        case 'f': strncpy(medium, optarg, PATH_MAX); break;
        case 'b': cluster = atoi(optarg); break;
        case 'l': break;                /* disk size limit: volume management, ignored */
        case 'o': break;                /* Version 2 headers: accepted, not implemented */
        case 'q':                       /* quiet: same as -r in AIX */
        case 'r': break;                /* assume first volume ready */
        case 'v': verbose++;  break;
        case 'e': break;                /* exclude regexp from packing (accepted, ignored) */
        case 'p': pflag++;    break;
        case 'S': break;                /* no operator interaction, assume ready */
        default:  usage();
        }
    }

    if (cluster < 1) cluster = DEF_CLUSTER;

    /* Open output */
    if (strcmp(medium, "-") == 0) {
        out_fd = STDOUT_FILENO;
    } else {
        out_fd = open(medium, O_WRONLY | O_CREAT | O_TRUNC, 0666);
        if (out_fd < 0) {
            fprintf(stderr, "backup: cannot open %s: %s\n",
                    medium, strerror(errno));
            exit(2);
        }
    }

    wbuf_init(cluster);
    time(&now);
    write_volume_hdr(now);

    /* Process filenames from stdin */
    while (fgets(fname, sizeof(fname), stdin) != NULL) {
        int len = (int)strlen(fname);
        if (len > 0 && fname[len - 1] == '\n')
            fname[--len] = '\0';
        if (len == 0)
            continue;
        process_file(fname);
    }
    if (ferror(stdin)) {
        fprintf(stderr, "backup: error reading from stdin\n");
        exit_code = 1;
    }

    write_end_hdr();

    if (wbuf_pos > 0)
        wbuf_flush();

    if (out_fd != STDOUT_FILENO)
        close(out_fd);

    return exit_code;
}
