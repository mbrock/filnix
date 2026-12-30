/* FTLC encodes a FILE as its descriptor plus one. It keeps the three
   standard streams separately from the table used by fopen. */
#include <config.h>
#include <fcntl.h>
#include <stdio.h>
#include "freadahead.h"
#include "freading.h"
#include "fseterr.h"

#define STREAM_COUNT (sizeof __ftl_files / sizeof __ftl_files[0])

void
fseterr (FILE *fp)
{
  unsigned int fd = fileno (fp);
  if (fd < 3)
    __ftl_std_err |= 1 << fd;
  else if (fd < STREAM_COUNT)
    __ftl_files[fd].err = 1;
}

size_t
freadahead (FILE *fp)
{
  unsigned int fd = fileno (fp);
  if (fd == 0)
    return __ftl_ilen - __ftl_ipos;
  if (fd < 3 || fd >= STREAM_COUNT)
    return 0;
  struct __ftl_stream *s = &__ftl_files[fd];
  long end = s->boff + s->len;
  return s->boff <= s->pos && s->pos < end ? end - s->pos : 0;
}

bool
freading (FILE *fp)
{
  unsigned int fd = fileno (fp);
  if (fd < 3 || fd >= STREAM_COUNT)
    return fd == 0;
  struct __ftl_stream *s = &__ftl_files[fd];
  /* A newly opened update stream is readable but has not read yet. */
  return s->readable && !s->wn
         && (s->len || s->eof || (fcntl (fd, F_GETFL) & O_ACCMODE) == O_RDONLY);
}

int
fpurge (FILE *fp)
{
  unsigned int fd = fileno (fp);
  if (fd == 0)
    __ftl_ipos = __ftl_ilen;
  else if (fd == 1)
    __ftl_olen = __ftl_osynced = 0;
  else if (3 <= fd && fd < STREAM_COUNT)
    {
      struct __ftl_stream *s = &__ftl_files[fd];
      s->pos += freadahead (fp);
      s->len = s->wn = s->ungot = 0;
    }
  return 0;
}
