// Feed the C encoder exactly the bytes Bend archived, including metadata.
#define main tar_cli
#include "../tar.c"
#undef main

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  crc_init();
  FILE *in = fopen(argv[1], "rb");
  if (!in) die(argv[1], strerror(errno));
  Stream stream = {0};
  stream_open(&stream, argv[3], atoi(argv[2]));
  u8 buf[65536];
  size_t n;
  while ((n = fread(buf, 1, sizeof buf, in))) feed(&stream, buf, n);
  if (ferror(in)) die(argv[1], strerror(errno));
  fclose(in);
  stream_close(&stream);
  return 0;
}
