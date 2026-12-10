#ifndef L2L_H
#define L2L_H

#include <stdbool.h>

#ifdef __cplusplus
extern "C" {
#endif

unsigned _BitInt(1) __l2l_any_i1(void);
_BitInt(8) __l2l_any_i8(void);
_BitInt(16) __l2l_any_i16(void);
_BitInt(32) __l2l_any_i32(void);
_BitInt(64) __l2l_any_i64(void);
void __l2l_assert(bool cond);
void __l2l_assume(bool cond);

#ifdef __cplusplus
}

#include <type_traits>

namespace l2l {

template <class T>
__attribute__((always_inline)) inline T any() {
  static_assert(std::is_integral_v<T>, "l2l::any requires an integral type");
  if constexpr (std::is_same_v<T, bool>) {
    return __l2l_any_i1();
  } else if constexpr (sizeof(T) == 1) {
    return __l2l_any_i8();
  } else if constexpr (sizeof(T) == 2) {
    return __l2l_any_i16();
  } else if constexpr (sizeof(T) == 4) {
    return __l2l_any_i32();
  } else {
    static_assert(sizeof(T) == 8, "l2l::any requires an integral type of at most 64 bits");
    return __l2l_any_i64();
  }
}

__attribute__((always_inline)) inline void (assert)(bool cond) {
  __l2l_assert(cond);
}

__attribute__((always_inline)) inline void assume(bool cond) {
  __l2l_assume(cond);
}

}
#endif

#endif
