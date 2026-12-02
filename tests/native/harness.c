/*
Native counterpart of the four recorded list fixtures.

The C layout is the admitted `extern struct { payload: u32, next: ?*Node }` at
the pinned x86-64 SysV target. Static assertions pin the layout the IR is
compiled against. The harness constructs the empty, singleton, repeated-payload
and noncontiguous-node lists, calls the natively linked `reverse` once per
fixture, checks the returned head identity, and traverses the result with a
finite node bound so a cycle fails instead of hanging. It prints the input and
observed post payload orders in the same form as the kernel reference driver.

The empty row is extra defined behavior of the emitted body, not a reversal
contract instance: the contract's precondition requires a nonempty node list.
*/

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct Node {
  uint32_t payload;
  struct Node *next;
};

_Static_assert(sizeof(struct Node) == 16, "record size");
_Static_assert(offsetof(struct Node, payload) == 0, "payload offset");
_Static_assert(offsetof(struct Node, next) == 8, "next offset");
_Static_assert(_Alignof(struct Node) == 8, "record alignment");
_Static_assert(sizeof(void *) == 8, "pointer size");

extern struct Node *reverse(struct Node *head);

#define MAX_NODES 8

static void die(const char *what, const char *name) {
  fprintf(stderr, "harness: %s: %s\n", name, what);
  exit(1);
}

static void *xcalloc(size_t count, size_t size, const char *name) {
  void *p = calloc(count, size);
  if (p == NULL) die("allocation failed", name);
  return p;
}

static size_t collect(const char *name, const struct Node *node,
                      uint32_t *out, size_t cap) {
  size_t n = 0;
  while (node != NULL) {
    if (n == cap) die("traversal exceeded the node bound", name);
    out[n++] = node->payload;
    node = node->next;
  }
  return n;
}

static void print_list(const char *name, const char *kind,
                       const uint32_t *xs, size_t n) {
  printf("%s %s [", name, kind);
  for (size_t i = 0; i < n; ++i) {
    if (i != 0) printf(", ");
    printf("%u", (unsigned)xs[i]);
  }
  printf("]\n");
}

static void expect_head(const char *name, const struct Node *expected,
                        const struct Node *got) {
  if (expected != got) die("returned head identity differs", name);
}

int main(void) {
  uint32_t in[MAX_NODES];
  uint32_t out[MAX_NODES];
  size_t n;

  /* empty: a null head, outside the reversal contract family */
  {
    struct Node *head = NULL;
    struct Node *reversed;
    n = collect("empty", head, in, MAX_NODES);
    print_list("empty", "input", in, n);
    reversed = reverse(head);
    expect_head("empty", NULL, reversed);
    n = collect("empty", reversed, out, MAX_NODES);
    print_list("empty", "reverse", out, n);
  }

  /* singleton: one allocation, payload 42, null link */
  {
    struct Node *head = xcalloc(1, sizeof *head, "singleton");
    struct Node *reversed;
    head->payload = 42;
    head->next = NULL;
    n = collect("singleton", head, in, MAX_NODES);
    print_list("singleton", "input", in, n);
    reversed = reverse(head);
    expect_head("singleton", head, reversed);
    n = collect("singleton", reversed, out, MAX_NODES);
    print_list("singleton", "reverse", out, n);
  }

  /* repeated: one two-node allocation, both payloads 7 */
  {
    struct Node *buf = xcalloc(2, sizeof *buf, "repeated");
    struct Node *head = &buf[0];
    struct Node *expected = &buf[1];
    struct Node *reversed;
    buf[0].payload = 7;
    buf[1].payload = 7;
    buf[0].next = &buf[1];
    buf[1].next = NULL;
    n = collect("repeated", head, in, MAX_NODES);
    print_list("repeated", "input", in, n);
    reversed = reverse(head);
    expect_head("repeated", expected, reversed);
    n = collect("repeated", reversed, out, MAX_NODES);
    print_list("repeated", "reverse", out, n);
  }

  /* noncontiguous: two separate allocations, payloads 7 then 9 */
  {
    struct Node *first = xcalloc(1, sizeof *first, "noncontiguous");
    struct Node *second = xcalloc(1, sizeof *second, "noncontiguous");
    struct Node *reversed;
    first->payload = 7;
    second->payload = 9;
    first->next = second;
    second->next = NULL;
    n = collect("noncontiguous", first, in, MAX_NODES);
    print_list("noncontiguous", "input", in, n);
    reversed = reverse(first);
    expect_head("noncontiguous", second, reversed);
    n = collect("noncontiguous", reversed, out, MAX_NODES);
    print_list("noncontiguous", "reverse", out, n);
  }

  return 0;
}
