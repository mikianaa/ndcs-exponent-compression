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
| `NDCS/Distortion.lean` | Theorem 4, Section 4: the stagewise distorted measure (past marginals unchanged, conditional point mass at most `a_k`, hit probability `(α - δ)₊ / (1 - δ)`) and the criterion: initial uncovered mass at most the sum of the expected hits |
| `NDCS/Alignment.lean` | Section 4.1: alignment of one coordinate. Replacing events `I_ℓ` with `Pr(I_ℓ) ≤ u(d_ℓ)` by `1[X ≥ d_ℓ]` for one variable `X` with tail `u` does not decrease `E(z + Σ w_ℓ 1[I_ℓ] - c)₊` |
| `NDCS/AlignChain.lean` | Section 4.1: alignment of all previous stages, for any measure built from kernels; every cylinder indicator is replaced by indicators of independent variables |
| `NDCS/Majorize.lean` | Section 4.2: an expectation over independent coordinates; replacing coordinates one at a time for functions that are separately below their chords and nondecreasing |
| `NDCS/Dyadic.lean` | Section 4.2: the one-dimensional dyadic comparison `E F(1 + X) ≤ E F(2^Y)` from `E θ_r(1 + X) ≤ Pr(Y ≥ r + 1)`; the paper's laws of `X` (tail `a x^{c-1}`) and `Y` satisfy it |
| `NDCS/Rules.lean` | Section 6: every pairwise intersecting family of sets of size at least two lies in one of the rules rank4, triple, pair, fork, triangle, star, with distinct designated elements |

Everything builds without `sorry`, and `scripts/CheckAxioms.lean` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Theorem 4: what remains

1. **Section 3.2, the 3,5 grids.** The special cases with a single `3` and a doubled `5`, using the same fibre and intersection lemmas.
2. **Stage bound.** Connect the hit at a stage to the cost `φ_q(F)`: the covered fraction is at most `Σ q^{-b} 1[E_{m,b}]`; after alignment, terms with the same `m` share their indicator, so the sum is at most `F / P`.
3. **Case envelopes.** For each case of the routing, bound the number `F` of eligible moduli at a stage by the count that the certificate uses: `H 2^{J'}` for the grids, the rule counts `R(u, v, w)` for the lists, the caps of Section 5 and the saturation argument, the large-centre and mixed counts of Section 7.
4. **Certified finite sums (Section 8).** The 36 integer certificates, with stages up to `N = 2500`. The dynamic programs must be written in Lean, proved to give upper bounds, and evaluated by the kernel itself. `native_decide` is not used, because it adds an axiom beyond the standard three. Kernel experiments show that evaluation split into lemmas of about `10^4` steps runs in linear time.
5. **Analytic tail.** The paper uses Dusart's bound `p_k > 12 k` beyond `J = 200000`. Mathlib has only Chebyshev-type bounds (`θ(x) ≤ x log 4`; primes in `(n, 2n]` divide the central binomial coefficient). An estimate shows these are **not** enough at the paper's `J`: they bound the number of primes in a dyadic block about twice too high, and the tail from `p_J` on becomes about 7 times the paper's tail, which exceeds the margin. Continuing the exact computation up to `2^25` (about `2.1 · 10^6` primes) and using dyadic Chebyshev blocks beyond gives a tail about `0.69` times the paper's. So the plan is:
   - certify the primes up to `2^25` in the kernel (segmented sieve on large natural numbers);
   - run the continuation of Section 8 up to `2^25`;
   - bound the rest by the third moment and Chebyshev blocks, proved in Lean from `Nat.primorial_le_4_pow` or the central binomial bound.
