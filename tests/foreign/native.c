/* Calls the export classify of the native executable of Verified/Examples/Foreign.lean on the
   decimal word of the command line and prints the result as a decimal word.  When the call ends
   with a nonzero lx_status, as after a rejected argument, it prints `trap` and the status and
   exits with status 2. */

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>

extern unsigned int lx_status;
void lx_init(void);
unsigned long long lxf_classify(unsigned long long);

int main(int argc, char **argv) {
  if (argc != 2 || argv[1][0] < '0' || argv[1][0] > '9') {
    fprintf(stderr, "usage: native WORD\n");
    return 1;
  }
  char *end;
  errno = 0;
  unsigned long long arg = strtoull(argv[1], &end, 10);
  if (errno != 0 || *end != '\0') {
    fprintf(stderr, "native: not a decimal word: %s\n", argv[1]);
    return 1;
  }
  lx_init();
  unsigned long long result = lxf_classify(arg);
  if (lx_status != 0) {
    printf("trap %u\n", lx_status);
    return 2;
  }
  printf("%llu\n", result);
  return 0;
}
