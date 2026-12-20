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
| `NDCS/TernarySlice.lean` | Theorem 4, Section 3: the ternary slice; base list and lists `A`, `B`, `C` as defined in the paper; distinct moduli in each list; `A` and `B ∪ C` intersecting; `C` meets `A`; moduli prime to `6` and greater than one; `A` empty when `6` is a modulus |
| `NDCS/Routing.lean` | Theorem 4, Section 3.1: singletons centre intersecting lists; the structural consequences used by the routing in cases 1, 2 and 3 |

Everything builds without `sorry`, and `scripts/CheckAxioms.lean` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Theorem 4

Theorem 4 is the analytic and computational core. The remaining steps, roughly in increasing difficulty:

1. **Section 3.2, the 3,5 grids.** The special cases with a single `3` and a doubled `5`, using the same fibre and intersection lemmas.
2. **Case envelopes.** For each case of the routing, state the structural envelope in the exact form that the bounds of Sections 5 to 7 consume: the rules rank4, triple, pair, fork, triangle and star, the caps and the saturation arguments.
3. **Distortion comparison (Section 4).** The stagewise measure on a finite CRT product, the bound by an increasing convex function, the alignment and dyadic majorization. This needs finite probability on product spaces and convexity arguments.
4. **Certified finite sums (Section 8).** The 36 integer certificates, with stages up to `N = 2500` and `J = 200000`. They must be checked by the Lean kernel itself. `native_decide` is not used, because it adds an axiom beyond the standard three.
5. **Analytic tail.** The paper uses Dusart's bound `p_k > 12 k` beyond `J`. Mathlib does not contain it. A planned replacement uses only Chebyshev's bound `θ(x) ≤ x log 4`, which follows from `Nat.primorial_le_4_pow` in Mathlib. By partial summation it gives `Σ_{P < q ≤ x} 1/q ≤ log 4 · (log log x − log log P) + o(1)`, so the third moment grows only like a power of `log x`, while the stage costs decay like `q^{-3}`. The resulting tail is still far below the margin.
