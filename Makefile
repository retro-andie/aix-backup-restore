CC      = cc
CFLAGS  = -Wall -ansi -pedantic -D_XOPEN_SOURCE=500
LDFLAGS =

all: backup restore

backup: backup.c
	$(CC) $(CFLAGS) $(LDFLAGS) -o backup backup.c

restore: restore.c
	$(CC) $(CFLAGS) $(LDFLAGS) -o restore restore.c

clean:
	rm -f backup restore

.PHONY: all clean
