"""Two finite checks for the reading notes. Does not certify the NDCS theorem."""
from itertools import combinations
from math import gcd, lcm, prod
from fractions import Fraction


def supports(n):
    p = 2
    ans = set()
    while p * p <= n:
        while n % p == 0:
            ans.add(p)
            n //= p
        p += 1
    if n > 1:
        ans.add(n)
    return ans


def conditions(D):
    L = lcm(*D)
    primes = supports(L)
    K, costs = set(primes), {}
    for p in primes:
        nbr = {q for q in primes - {p} if any(d % (p*q) == 0 for d in D)}
        high = L % (p*p) == 0
        if high:
            K.add(p*p)
        K.update(p*q for q in nbr)
        costs[p] = len(nbr) + int(high)
    return K, costs


def check():
    assert __debug__
    # Strict difference between K(D) containment and full divisor closure.
    P = {5, 7, 11, 13}
    D = P | {p*q for p, q in combinations(P, 2)} | {prod(P)}
    K, costs = conditions(D)
    assert K < D and 385 not in D and prod(P) % 385 == 0
    assert all(costs[p] == 3 < p for p in P)
    # Recount the non-cover in report 387, equation CC21.
    residues = {3: 0, 5: 0, 7: 0, 9: 1, 45: 11, 63: 50}
    D = set(residues)
    K, costs = conditions(D)
    assert K - D == {15, 21} and costs[3] == 3
    pairs = list(combinations(D, 2))
    assert all(gcd(d, e) == 1 or (residues[d]-residues[e]) % gcd(d, e)
               for d, e in pairs)
    L = lcm(*D)
    U = sum(all(x % d != r for d, r in residues.items()) for x in range(L))
    psi = sum((Fraction((-1)**k, prod(J)) for k in range(len(D)+1)
               for J in combinations(D, k)
               if all(gcd(x, y) == 1 for x, y in combinations(J, 2))), Fraction())
    assert (U, L) == (110, 315) and psi == Fraction(U, L)
    print(f"PASS. K(D) example and report 387 CC21. Uncovered {U}/{L} = {psi}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O")
    check()
