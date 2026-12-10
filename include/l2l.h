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
#endif

#endif
