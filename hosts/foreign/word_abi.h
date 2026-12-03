/* The ABI of the bridge between a program compiled by verified_compile_wasi and the C functions
   that it calls.  The program calls a C function as a flat call whose parameters are words,
   inputs, outputs, and result words.  The Wasmtime host and the native executable read the
   call's core arguments, check that each buffer and result word lies in the program's memory,
   and call the bridge's function with the words, the addresses and lengths of the buffers, and
   room for the result words.  The bridge converts a word or a length to a C type with the
   functions below, which return 0 for a value outside the type's range, read as two's complement
   for a signed type; the bridge then returns errno 61 without calling the C function.  No
   conversion relies on behavior that C11 leaves to the implementation: a word above the signed
   maximum is decoded by arithmetic, and a signed value becomes a word by the conversion to an
   unsigned type, which C11 6.3.1.3 defines modulo 2^64. */

#ifndef LEANEXE_FOREIGN_WORD_ABI_H
#define LEANEXE_FOREIGN_WORD_ABI_H

#include <limits.h>
#include <stddef.h>
#include <stdint.h>

_Static_assert(CHAR_BIT == 8 && ULLONG_MAX == UINT64_MAX, "unsigned long long has 64 bits");
_Static_assert(ULONG_MAX == UINT64_MAX && LONG_MAX == INT64_MAX && LONG_MIN == INT64_MIN,
               "long has 64 bits");
_Static_assert(LLONG_MAX == INT64_MAX && LLONG_MIN == INT64_MIN, "long long has 64 bits");
_Static_assert(INT_MAX == INT32_MAX && INT_MIN == INT32_MIN && UINT_MAX == UINT32_MAX,
               "int has 32 bits");
_Static_assert(SIZE_MAX == UINT64_MAX, "size_t has 64 bits");

/* A function of the bridge: 0 with the result words in `results`, or an errno. */
typedef int lx_foreign_function(const unsigned long long *words, unsigned char *const *buffers,
                                const unsigned long long *lengths, unsigned long long *results);

/* A C function of the program: the WebAssembly module and name of its import, the kinds of the
   call's parameters, one letter each (`w` a word, `i` an input, `o` an output, `r` a result
   word), and the bridge's function. */
typedef struct {
  const char *module;
  const char *name;
  const char *kinds;
  lx_foreign_function *call;
} lx_foreign_import;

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

static inline int lx_word_size(unsigned long long w, size_t *out) {
  *out = (size_t)w;
  return 1;
}

static inline unsigned long long lx_int_word(int v) { return (unsigned long long)(long long)v; }
static inline unsigned long long lx_uint_word(unsigned v) { return v; }
static inline unsigned long long lx_long_word(long v) { return (unsigned long long)v; }
static inline unsigned long long lx_ulong_word(unsigned long v) { return v; }
static inline unsigned long long lx_llong_word(long long v) { return (unsigned long long)v; }
static inline unsigned long long lx_ullong_word(unsigned long long v) { return v; }
static inline unsigned long long lx_size_word(size_t v) { return v; }

#endif
