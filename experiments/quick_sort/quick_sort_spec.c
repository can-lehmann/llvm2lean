#include <stdlib.h>
#include "l2l.h"
#include "../../test/source/quick_sort.c"

void quick_sort_spec(void) {
  int size = __l2l_any_i32();
  __l2l_assume(size >= 0);
  int* array = malloc(sizeof(int) * size);
  for (int i = 0; i < size; i++) {
    array[i] = __l2l_any_i32();
  }
  quick_sort(array, 0, size - 1);
  for (int i = 0; i + 1 < size; i++) {
    __l2l_assert(array[i] <= array[i + 1]);
  }
  free(array);
}
