"""Behavior checks for the ``_zigolean_dict`` extension.

Run from a checkout after building the extension::

    bash python/checks/build_dict_ext.sh
    python3.12 python/checks/test_dict_ext.py

The ``_build`` directory is placed on ``sys.path`` before the import, so an
unbuilt extension fails with ``ModuleNotFoundError`` rather than picking up a
same-named module from elsewhere.  Every check asserts the parsed ``dict``
contents in order with exact exception classes.
"""

import gc
import importlib
import pathlib
import sys
import unittest

_CHECKS_DIR = pathlib.Path(__file__).resolve().parent
_BUILD_DIR = _CHECKS_DIR / "_build"
sys.path.insert(0, str(_BUILD_DIR))

try:
    _zigolean_dict = importlib.import_module("_zigolean_dict")
except ModuleNotFoundError as exc:
    exc.add_note(f"build the extension first: bash {_CHECKS_DIR / 'build_dict_ext.sh'}")
    raise

build = _zigolean_dict.build


class ApiCase(unittest.TestCase):
    def assertRaisesExact(self, exc_type, fn, *args, **kwargs):
        with self.assertRaises(exc_type) as ctx:
            fn(*args, **kwargs)
        self.assertIs(type(ctx.exception), exc_type)
        return ctx.exception

    def assert_items(self, result, expected):
        self.assertIs(type(result), dict)
        self.assertEqual(list(result.items()), expected)


class Success(ApiCase):
    def test_returns_exact_dict_in_order(self):
        result = build(("a", "b"), (1, 2))
        self.assert_items(result, [("a", 1), ("b", 2)])
        self.assertEqual(list(result.keys()), ["a", "b"])

    def test_duplicate_equal_but_distinct_keys(self):
        first = "k1"
        second = "".join(["k", "1"])
        self.assertIsNot(first, second)
        self.assertEqual(first, second)
        result = build(("a", first, second), (0, 1, 2))
        self.assert_items(result, [("a", 0), ("k1", 2)])
        self.assertIs(next(iter(result.values())), 0)
        self.assertIs(next(iter(result.keys())), "a")
        stored_key = list(result.keys())[1]
        self.assertIs(stored_key, first)

    def test_empty_input_distinct_results(self):
        first = build((), ())
        second = build((), ())
        self.assert_items(first, [])
        self.assertIs(type(second), dict)
        self.assertEqual(second, {})
        self.assertIsNot(first, second)


class Validation(ApiCase):
    def test_non_tuple_arguments(self):
        self.assertRaisesExact(TypeError, build, [], ())
        self.assertRaisesExact(TypeError, build, (), [])
        self.assertRaisesExact(TypeError, build, 0, ())

    def test_keys_and_values_are_positional_only(self):
        self.assertRaisesExact(TypeError, build, keys=("a",), values=(1,))
        self.assertRaisesExact(TypeError, build, ("a",), values=(1,))
        self.assert_items(build(("a",), (1,)), [("a", 1)])

    def test_length_mismatch(self):
        self.assertRaisesExact(ValueError, build, ("a",), (1, 2))
        self.assertRaisesExact(ValueError, build, ("a", "b"), (1,))

    def test_inject_below_range(self):
        self.assertRaisesExact(ValueError, build, ("a",), (1,), inject_at=-3)
        self.assertRaisesExact(ValueError, build, (), (), inject_at=-3)

    def test_integer_key_is_accepted(self):
        result = build((1,), ("v",))
        self.assert_items(result, [(1, "v")])
        key = next(iter(result))
        self.assertIs(type(key), int)

    def test_unhashable_key_fails_in_insertion(self):
        self.assertRaisesExact(TypeError, build, (["x"],), ("v",))
        self.assertEqual(sys.exc_info(), (None, None, None))


class Injection(ApiCase):
    def test_allocation_injection(self):
        self.assertRaisesExact(MemoryError, build, ("a",), (1,), inject_at=-2)
        self.assertEqual(sys.exc_info(), (None, None, None))
        self.assert_items(build(("a",), (1,)), [("a", 1)])

    def test_insertion_injection_at_boundaries(self):
        keys = ("a", "b")
        values = (1, 2)
        for inject_at in (0, len(keys) - 1):
            with self.subTest(inject_at=inject_at):
                self.assertRaisesExact(MemoryError, build, keys, values, inject_at=inject_at)
                self.assertEqual(sys.exc_info(), (None, None, None))
                self.assert_items(build(keys, values), [("a", 1), ("b", 2)])

    def test_insertion_at_length_is_noop(self):
        keys = ("a", "b")
        values = (1, 2)
        self.assert_items(build(keys, values, inject_at=len(keys)), [("a", 1), ("b", 2)])
        self.assert_items(build(keys, values, inject_at=-1), [("a", 1), ("b", 2)])

    def test_module_reuse_after_failure(self):
        keys = ("a", "b")
        values = (1, 2)
        self.assertRaisesExact(MemoryError, build, keys, values, inject_at=0)
        self.assert_items(build(keys, values), [("a", 1), ("b", 2)])
        self.assertRaisesExact(MemoryError, build, keys, values, inject_at=-2)
        self.assert_items(build(keys, values), [("a", 1), ("b", 2)])


def _refcounts(objects):
    return tuple(sys.getrefcount(obj) for obj in objects)


class Resources(ApiCase):
    def test_input_refcounts(self):
        class Payload:
            pass

        k0 = "".join(["ref", "k0"])
        k1 = "".join(["ref", "k1"])
        v0 = Payload()
        v1 = Payload()
        keys = (k0, k1)
        values = (v0, v1)
        tracked = (keys, values, k0, k1, v0, v1)

        before = _refcounts(tracked)
        build(keys, values)
        self.assertEqual(_refcounts(tracked), before)

        self.assertRaisesExact(MemoryError, build, keys, values, inject_at=1)
        self.assertEqual(sys.exc_info(), (None, None, None))
        self.assertEqual(_refcounts(tracked), before)

        bad_key = []
        bad_value = Payload()
        bad_keys = (bad_key,)
        bad_values = (bad_value,)
        before_bad = _refcounts((bad_keys, bad_values, bad_key, bad_value))
        self.assertRaisesExact(TypeError, build, bad_keys, bad_values)
        self.assertEqual(sys.exc_info(), (None, None, None))
        self.assertEqual(_refcounts((bad_keys, bad_values, bad_key, bad_value)), before_bad)

    def test_allocated_blocks_stable(self):
        gc.collect()
        keys = ("a", "b")
        values = (1, 2)

        for _ in range(20):
            build(keys, values)
        gc.collect()
        before_success = sys.getallocatedblocks()
        for _ in range(1000):
            build(keys, values)
        gc.collect()
        after_success = sys.getallocatedblocks()
        self.assertLessEqual(after_success - before_success, 64)

        try:
            build(keys, values, inject_at=1)
        except MemoryError:
            pass
        gc.collect()
        before_failure = sys.getallocatedblocks()
        for _ in range(1000):
            try:
                build(keys, values, inject_at=1)
            except MemoryError:
                pass
        gc.collect()
        after_failure = sys.getallocatedblocks()
        self.assertLessEqual(after_failure - before_failure, 64)


if __name__ == "__main__":
    unittest.main(verbosity=2)
