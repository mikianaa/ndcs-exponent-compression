"""Exact sufficient test for Theorem 1. A failed test is inconclusive.

Run without arguments for finite regression checks, or pass distinct moduli
greater than one. No residue assignments are needed by the test.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
import argparse

PRIMES = (2, 3, 5, 7, 11, 13)


def compress(moduli, p):
    """Return the set image under T_p, followed by c_p for the input set."""
    levels = {}
    image = set()
    for d in moduli:
        m, j = d, 0
        while m % p == 0:
            j += 1
            m //= p
        if j:
            levels.setdefault(m, set()).add(j)
            image.add(p * m)
        else:
            image.add(d)
    cost = sum((Fraction(1, p ** (j - 1)) for js in levels.values()
                for j in js if j > min(js)), Fraction(0))
    return frozenset(image), cost


def successful_orders(moduli):
    """Yield orders and exact pre-compression costs, pruning failed prefixes."""
    moduli = tuple(moduli)
    if not moduli or any(d <= 1 for d in moduli) or len(set(moduli)) != len(moduli):
        raise ValueError("use a nonempty list of distinct integers greater than 1")

    def search(current, remaining, trace):
        if not remaining:
            yield trace
        for p in remaining:
            image, cost = compress(current, p)
            if cost < 1:
                yield from search(image, tuple(q for q in remaining if q != p),
                                  trace + ((p, cost),))
    yield from search(frozenset(moduli), PRIMES, ())


def self_test():
    if not __debug__:
        raise RuntimeError("enable assertions")
    D = (2, 3, 6, 12, 18, 36)
    assert sum(Fraction(1, d) for d in D) == Fraction(7, 6)
    assert compress(D, 2)[1] == 1
    E, cost = compress(D, 3)
    assert E == {2, 3, 6, 12} and cost == Fraction(2, 3)
    assert compress(E, 2) == ({2, 3, 6}, Fraction(1, 2))
    actual = {tuple(p for p, _ in trace) for trace in successful_orders(D)}
    assert actual == {o for o in permutations(PRIMES) if o.index(3) < o.index(2)}
    assert len(actual) == 360
    assert len(list(successful_orders((2, 3, 5, 6, 10, 15, 30, 17)))) == 720
    assert compress((6, 12, 18, 36, 54, 108), 3)[1] == Fraction(8, 9)
    assert next(successful_orders((2, 3, 4, 6, 9, 12, 18, 36)), None) is None
    assert compress((3, 12, 48), 2) == ({3, 6}, Fraction(1, 8))
    assert compress((2, 4, 8, 16), 2) == ({2}, Fraction(7, 8))
    for length in range(len(D) + 1):
        for sub in combinations(D, length):
            for p in PRIMES:
                image, cost = compress(sub, p)
                full, full_cost = compress(D, p)
                assert cost <= full_cost and image <= full

    # Exhaust simultaneous prefix selections for the indicated list sizes.
    # Repeated prefixes cannot obstruct any additional lifts.
    count = 0
    for p, n2, n3 in ((2, 1, 3), (3, 2, 2), (5, 4, 0)):
        for i, j in product(range(n2 + 1), range(n3 + 1)):
            if i * p + j >= p * p:
                continue
            for level2 in combinations(range(p**2), i):
                for level3 in combinations(range(p**3), j):
                    for first in range(p):
                        assert any(x % (p**2) not in level2 and x not in level3
                                   for x in range(first, p**3, p))
                    count += 1
        # At equality, the p children 0,p,...,(p-1)p cover digit zero.
        assert all(x % (p**2) in range(0, p**2, p) for x in range(0, p**3, p))
    print(f"PASS. 360/720 orders for the example, 64 subsets, {count} prefix selections.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", nargs="*", type=int)
    args = parser.parse_args()
    if not args.moduli:
        self_test()
    else:
        try:
            trace = next(successful_orders(args.moduli), None)
        except ValueError as exc:
            parser.error(str(exc))
        if trace is None:
            print("Inconclusive. No order meets the sufficient condition.")
        else:
            print("Theorem 1 applies. Prime and cost before each step:")
            for p, cost in trace:
                print(p, cost)
