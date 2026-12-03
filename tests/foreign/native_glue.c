/* The C functions of a bridge for the native executable of tests/TestSupport/Foreign/Native.lean,
   which runs a program's actions with Lean's interpreter of actions.  leanexe_foreign_load loads
   the bridge, a shared library with the table lx_foreign_imports of hosts/foreign/word_abi.h.
   leanexe_foreign_call calls the C function of a flat call with the call's words, inputs, and the
   capacities of its outputs, each in the order of the call's parameters, and returns the bridge's
   errno and the call's outputs in parameter order: each output's bytes, which start as zeros, and
   each result word as eight bytes, least significant first. */

#include <dlfcn.h>
#include <stdint.h>
#include <string.h>

#include <lean/lean.h>

#include "word_abi.h"

enum { max_params = 16 };

static const lx_foreign_import *imports;
static unsigned import_count;

static lean_obj_res user_error(const char *message) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

LEAN_EXPORT lean_obj_res leanexe_foreign_load(b_lean_obj_arg path, lean_obj_arg world) {
  (void)world;
  void *bridge = dlopen(lean_string_cstr(path), RTLD_NOW | RTLD_LOCAL);
  if (bridge == NULL) {
    return user_error(dlerror());
  }
  const lx_foreign_import *table = dlsym(bridge, "lx_foreign_imports");
  const unsigned *count = dlsym(bridge, "lx_foreign_import_count");
  if (table == NULL || count == NULL) {
    return user_error("the bridge has no table of C functions");
  }
  imports = table;
  import_count = *count;
  return lean_io_result_mk_ok(lean_box(0));
}

static void release(lean_object **objects, size_t count) {
  for (size_t i = 0; i < count; i++) {
    if (objects[i] != NULL) {
      lean_dec(objects[i]);
    }
  }
}

LEAN_EXPORT lean_obj_res leanexe_foreign_call(b_lean_obj_arg module, b_lean_obj_arg name,
                                              b_lean_obj_arg words, b_lean_obj_arg inputs,
                                              b_lean_obj_arg capacities, lean_obj_arg world) {
  (void)world;
  const lx_foreign_import *import = NULL;
  for (unsigned i = 0; i < import_count; i++) {
    if (strcmp(imports[i].module, lean_string_cstr(module)) == 0 &&
        strcmp(imports[i].name, lean_string_cstr(name)) == 0) {
      import = &imports[i];
    }
  }
  if (import == NULL) {
    return user_error("the bridge has no such C function");
  }
  size_t kinds = strlen(import->kinds);
  if (kinds > max_params) {
    return user_error("a C function of the bridge has more than 16 parameters");
  }
  unsigned long long word_values[max_params];
  unsigned char *buffers[max_params];
  unsigned long long lengths[max_params];
  unsigned long long results[max_params];
  lean_object *outputs[max_params] = {0};
  size_t word = 0, input = 0, capacity = 0, buffer = 0;
  for (size_t k = 0; k < kinds; k++) {
    char kind = import->kinds[k];
    if (kind == 'w') {
      if (word >= lean_array_size(words)) {
        release(outputs, buffer);
        return user_error("a C call has too few words");
      }
      word_values[word] = lean_unbox_uint64(lean_array_get_core(words, word));
      word++;
    } else if (kind == 'i') {
      if (input >= lean_array_size(inputs)) {
        release(outputs, buffer);
        return user_error("a C call has too few inputs");
      }
      lean_object *bytes = lean_array_get_core(inputs, input++);
      buffers[buffer] = lean_sarray_cptr(bytes);
      lengths[buffer++] = lean_sarray_size(bytes);
    } else if (kind == 'o') {
      if (capacity >= lean_array_size(capacities)) {
        release(outputs, buffer);
        return user_error("a C call has too few outputs");
      }
      unsigned long long size = lean_unbox_uint64(lean_array_get_core(capacities, capacity++));
      if (size > UINT32_MAX) {
        release(outputs, buffer);
        return user_error("an output of a C call has 2^32 bytes or more");
      }
      lean_object *bytes = lean_alloc_sarray(1, (size_t)size, (size_t)size);
      memset(lean_sarray_cptr(bytes), 0, (size_t)size);
      outputs[buffer] = bytes;
      buffers[buffer] = lean_sarray_cptr(bytes);
      lengths[buffer++] = size;
    } else if (kind != 'r') {
      release(outputs, buffer);
      return user_error("a C function of the bridge has an unknown parameter kind");
    }
  }
  int errno_value = import->call(word_values, buffers, lengths, results);
  lean_object *replies = lean_mk_empty_array_with_capacity(lean_box(kinds));
  size_t output = 0, result = 0;
  for (size_t k = 0; k < kinds; k++) {
    char kind = import->kinds[k];
    if (kind == 'i' || kind == 'o') {
      if (kind == 'o') {
        replies = lean_array_push(replies, outputs[output]);
        outputs[output] = NULL;
      }
      output++;
    } else if (kind == 'r') {
      lean_object *bytes = lean_alloc_sarray(1, 8, 8);
      for (size_t byte = 0; byte < 8; byte++) {
        lean_sarray_cptr(bytes)[byte] = (uint8_t)(results[result] >> (8 * byte));
      }
      result++;
      replies = lean_array_push(replies, bytes);
    }
  }
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)errno_value));
  lean_ctor_set(pair, 1, replies);
  return lean_io_result_mk_ok(pair);
}
