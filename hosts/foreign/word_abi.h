/* The word ABI of the C functions that a program compiled by verified_compile imports.  Every
   argument and result travels as one 64-bit word.  A conversion from a word to a C type returns
   0 when the word lies outside the type's range, read as two's complement for a signed type, and
   the bridge then rejects the call without calling the C function.  No conversion relies on
   behavior that C11 leaves to the implementation: a word above the signed maximum is decoded
   arithmetically, and a signed value becomes a word by the conversion to an unsigned type, which
   C11 6.3.1.3 defines modulo 2^64. */

#ifndef LEANEXE_FOREIGN_WORD_ABI_H
#define LEANEXE_FOREIGN_WORD_ABI_H

#include <limits.h>
#include <stdint.h>

_Static_assert(CHAR_BIT == 8 && ULLONG_MAX == UINT64_MAX, "unsigned long long has 64 bits");
_Static_assert(ULONG_MAX == UINT64_MAX && LONG_MAX == INT64_MAX && LONG_MIN == INT64_MIN,
               "long has 64 bits");
_Static_assert(LLONG_MAX == INT64_MAX && LLONG_MIN == INT64_MIN, "long long has 64 bits");
_Static_assert(INT_MAX == INT32_MAX && INT_MIN == INT32_MIN && UINT_MAX == UINT32_MAX,
               "int has 32 bits");

/* An import of the program: the WebAssembly module and name of the import, its number of
   parameters, and the bridge function, which returns 0 with the result in `*result`, or 1 when a
   word lies outside its parameter's C type. */
typedef struct {
  const char *module;
  const char *name;
  unsigned arity;
  int (*call)(const unsigned long long *args, unsigned long long *result);
} lx_foreign_import;

/* The value of `lx_status` after a native call that the bridge rejects.  The translator's trap
   codes are 1 to 3. */
enum { lx_foreign_rejected = 4 };

static inline int lx_word_llong(unsigned long long w, long long *out) {
  *out = w <= (unsigned long long)LLONG_MAX ? (long long)w : -(long long)(ULLONG_MAX - w) - 1;
  return 1;
}

static inline int lx_word_long(unsigned long long w, long *out) {
  long long v;
  lx_word_llong(w, &v);
  *out = (long)v;
  return 1;
}

static inline int lx_word_int(unsigned long long w, int *out) {
  long long v;
  lx_word_llong(w, &v);
  if (v < INT_MIN || v > INT_MAX) {
    return 0;
  }
  *out = (int)v;
  return 1;
}

static inline int lx_word_uint(unsigned long long w, unsigned *out) {
  if (w > UINT_MAX) {
    return 0;
  }
  *out = (unsigned)w;
  return 1;
}

static inline int lx_word_ulong(unsigned long long w, unsigned long *out) {
  *out = (unsigned long)w;
  return 1;
}

static inline int lx_word_ullong(unsigned long long w, unsigned long long *out) {
  *out = w;
  return 1;
}

static inline unsigned long long lx_int_word(int v) { return (unsigned long long)(long long)v; }
static inline unsigned long long lx_uint_word(unsigned v) { return v; }
static inline unsigned long long lx_long_word(long v) { return (unsigned long long)v; }
static inline unsigned long long lx_ulong_word(unsigned long v) { return v; }
static inline unsigned long long lx_llong_word(long long v) { return (unsigned long long)v; }
static inline unsigned long long lx_ullong_word(unsigned long long v) { return v; }

#endif
