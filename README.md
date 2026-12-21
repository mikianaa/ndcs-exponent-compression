# Exponent compression in nearly disjoint covering systems

**Yu Hashimoto** · **Preprint v1 · 20 December 2026** · [Paper (PDF)](paper/NDCS-prime-power-compression.pdf) · [LaTeX source](paper/main.tex) · [日本語の証明ノート](docs/GENERAL_17_JA.md)

In 1988 Berger, Erdős, Felzenbaum and Fraenkel asked whether the integers can be covered by finitely many residue classes with distinct moduli greater than one, where two classes may meet only if their moduli are coprime. Such a cover is a *nearly disjoint covering system* (NDCS).

**Main consequence.** There is no NDCS whose moduli are all square-free. This includes systems with least modulus 2 or 3. Equivalently, in every covering of the integers by distinct square-free moduli greater than one, some two classes with non-coprime moduli intersect.

The paper proves a more general sufficient condition. It excludes an NDCS whenever the moduli have exponent at most one at each of 2, 3, 5, 7, 11 and 13. Exponents at larger primes are unrestricted. An exponent compression lemma extends this to certain repeated prime powers.

> **Status.** This is a computer-assisted proof that has **not yet been independently reviewed**. The finite computations are reproducible with the standard library of Python. The Lean formalization in [`lean/`](lean/) proves Lemma 3 and derives Theorem 1 and Corollary 2 from Theorem 4. Theorem 4 itself, the analytic and computational core, is not yet formalized. See [Formalization status](#formalization-status).

## How the argument fits together

1. **Lemma 3** restricts a prime-power coordinate to one lift of each first digit. A bound on repeated positive exponents keeps the surviving moduli distinct.
2. **Theorem 4** excludes an NDCS whenever the moduli have exponent at most one at the first six primes. Sections 3–8 give the case analysis, a distortion comparison and certified finite sums.
3. **Theorem 1** applies the lemma in a suitable order and then Theorem 4. **Corollary 2** follows because every compression cost vanishes for square-free moduli.

## Reproduce the computations

Use Python 3.12 or later with assertions enabled. Only the standard library is needed. The script works in a temporary directory and compares the results with the stored certificates exactly.

```sh
cd verification
python experiments/reproduce.py
```

It takes about one to two minutes. Expected results:

| Check | Expected result |
| --- | --- |
| [Exponent compression](verification/experiments/check_compression.py) | 360 of the 720 orders work for the example in Section 2 |
| [Main calculation](verification/experiments/verify_general.py) | [36 upper bounds](verification/results/general17_certificate.json), largest 0.998817789 rounded up |
| [Numerical audit](verification/experiments/audit_general.py) | [All 36 values](verification/results/general17_audit.json) agree within 0.000001 using different arithmetic |
| [Boundary test](verification/experiments/probe_general13.py) | Three bounds exceed one if arbitrary powers are allowed from 13. This is inconclusive |
| [Literature examples](verification/experiments/check_literature_examples.py) | An example from the literature leaves 110 of 315 residues uncovered |

The certificates store integer numerators with a common scale. The margin below one bounds a probability in a distorted measure. It is not a lower bound for the natural density of uncovered integers.

The primary and audit programs share the case classification. Their agreement checks the numerical estimates, not the case analysis.

## Formalization status

The Lean 4 project in [`lean/`](lean/) uses Mathlib. Build it with `lake build` inside that folder.

| Part of the paper | Lean status |
| --- | --- |
| Definitions of ND, covering and NDCS | Formalized |
| Two classes meet iff residues agree modulo the gcd | Proved |
| ND restated as incongruence modulo the gcd | Proved |
| Corollary 2 from Theorem 4 | Proved, with Theorem 4 as an explicit hypothesis |
| Lemma 3, restriction to one lift per first digit | Proved (`NDCS.compression`) |
| Lemma 3, the sufficient condition `c_p(D) < 1` for the lifts | Proved (`NDCS.lifts_of_cost_lt_one`) |
| Theorem 1 from Lemma 3 and Theorem 4 | Proved, with Theorem 4 as an explicit hypothesis (`NDCS.theorem1`) |
| Theorem 4, Section 3: prime-class insertion, parity and fibre restrictions | Proved (`NDCS/NormalForm.lean`) |
| Theorem 4, Section 3: the ternary slice and the lists `A`, `B`, `C` | Proved (`NDCS/TernarySlice.lean`) |
| Theorem 4, Section 3.1: the structural facts behind the routing | Proved (`NDCS/Routing.lean`) |
| Theorem 4, Section 4: the distorted measure and the coverage criterion | Proved (`NDCS/Distortion.lean`) |
| Theorem 4, Section 4.1: alignment of the previous coordinates | Proved (`NDCS/Alignment.lean`, `NDCS/AlignChain.lean`) |
| Theorem 4, Section 4.2: dyadic majorization | Proved (`NDCS/Majorize.lean`, `NDCS/Dyadic.lean`) |
| Theorem 4, Section 6: classification of singleton-free intersecting lists into the six rules | Proved (`NDCS/Rules.lean`) |
| Theorem 4: 3,5 grids, stage bound, case envelopes, certified sums, tail | Not yet formalized, see [`lean/ROADMAP.md`](lean/ROADMAP.md) |

No statement of the paper is assumed as an `axiom`. Theorem 4 appears only as a named hypothesis `SixPrimeTheorem` in the statements that depend on it.

## Repository layout

```
paper/          LaTeX source and PDF
verification/   Python programs and stored certificates
lean/           Lean 4 formalization (Mathlib)
docs/           Japanese proof note and further reading
hexagon/        Submission metadata for the Hexagon repository
```

## How to cite

See [CITATION.cff](CITATION.cff).

## AI assistance

All proofs, the verification programs and the manuscript were produced by **OpenAI Codex Astra 6.3**, an AI system. Yu Hashimoto directed the work and is responsible for its publication. The Lean formalization and this repository were prepared with Claude (Anthropic). The case analysis and its translation into the computation require independent review. No priority claim is made.

## License

Code and the Lean formalization: MIT, see [LICENSE](LICENSE). The paper text and figures: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
