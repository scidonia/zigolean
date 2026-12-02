/*
The C layout probe for the admitted record.

Static assertions refuse a layout other than the pinned x86-64 SysV one, and
the program prints the measured values in the exact line the gate compares.
*/

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

struct Node {
  uint32_t payload;
  struct Node *next;
};

_Static_assert(sizeof(struct Node) == 16, "record size");
_Static_assert(offsetof(struct Node, payload) == 0, "payload offset");
_Static_assert(offsetof(struct Node, next) == 8, "next offset");
_Static_assert(_Alignof(struct Node) == 8, "record alignment");
_Static_assert(sizeof(void *) == 8, "pointer size");

int main(void) {
  printf("payload=%zu next=%zu size=%zu align=%zu ptr=%zu\n",
         offsetof(struct Node, payload),
         offsetof(struct Node, next),
         sizeof(struct Node),
         _Alignof(struct Node),
         sizeof(void *));
  return 0;
}
