# Lean formalization roadmap

## Done

| File | Content |
| --- | --- |
| `NDCS/Basic.lean` | Definitions; two classes meet iff residues agree modulo the gcd; ND as incongruence |
| `NDCS/Squarefree.lean` | Statement of Theorem 4 as `SixPrimeTheorem`; Corollary 2 in both forms from it |
| `NDCS/Compression.lean` | Lemma 3: restriction to one lift per first digit |
| `NDCS/Cost.lean` | Lemma 3: `c_p(D) < 1` guarantees the lifts |
| `NDCS/Theorem1.lean` | Theorem 1 from Lemma 3 and Theorem 4, for any list of primes containing the six |
| `NDCS/NormalForm.lean` | Theorem 4, Section 3: inserting prime classes; parity restriction to odd lists with at most two copies and intersecting doubled moduli; restriction to any fibre of a prime for indexed families |
| `NDCS/TernarySlice.lean` | Theorem 4, Section 3: the ternary slice; base list and lists `A`, `B`, `C`; distinct moduli in each list; `A` and `B ∪ C` intersecting; `C` meets `A`; moduli prime to `6` and greater than one; `A` empty when `6` is a modulus |

Everything builds without `sorry`, and `scripts/CheckAxioms.lean` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Theorem 4

Theorem 4 is the analytic and computational core. A full formalization splits into the following steps, roughly in increasing difficulty.

1. **Normal form (Section 3).** Done: insertion of prime classes, the parity restriction, the general fibre restriction and the lists on a ternary slice. Not yet formalized: the remark that the support of a class `3d` with one copy on each slice also meets every support in `A`.
2. **Slices and routing (Sections 3.1, 4–7).** The case split into intersecting lists, centres and the 3,5 grids. This is finite combinatorics on prime supports.
3. **Distortion comparison (Section 4).** The stagewise measure on a finite CRT product, the bound by an increasing convex function, the alignment and dyadic majorization. This needs finite probability on product spaces and convexity arguments.
4. **Certified finite sums (Section 8).** The 36 integer certificates. Two routes are possible. One is to reimplement the computation in Lean and check it by `decide` or native evaluation. The other is to verify the stored certificates with a checked kernel. The stages up to `N = 2500` and `J = 200000` are large.
5. **Analytic tail.** The continuation beyond `J` uses the prime bound `p_k > 12 k` from Dusart. Mathlib does not contain this explicit bound, so it must be formalized or replaced by a weaker bound that is provable in Lean with a longer finite computation.
