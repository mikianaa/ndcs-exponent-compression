# NDCS Proof Mastery Test

**Reading:** Yu Hashimoto, [*Exponent compression in nearly disjoint covering systems*](../paper/main.tex), preprint v1 (20 December 2026).

This assessment tests whether a reader can reconstruct the mathematical reasoning, not just recall the results or run the Lean/Python verification.

## Instructions

- Ten questions, 10 points each, for a total of 100 points.
- Suggested duration: 90–120 minutes; written or oral answers, in English or Japanese.
- Questions 1–8: closed-book. Questions 9–10: the manuscript may be consulted. No AI assistance during the assessment.
- Explain the justification for each step, including the scope of each conclusion. Mathematical understanding, not English fluency, determines the score.
- Pass: at least 80/100 overall **and** at least 6/10 on every question. Partial credit is available for correct reasoning. Retest any gaps with a fresh question covering the same objective.

For an unseen assessment, do not read the questions below before taking the test. The answer key is deliberately not included.

## A. Definitions and exponent compression (30 points)

### 1. Nearly disjoint covering systems (10 points; Section 1)

State precisely the definitions of a nearly disjoint (ND) assignment and an ND covering system. For two residue classes $a\pmod d$ and $b\pmod e$, prove the intersection criterion and explain why coprime moduli necessarily intersect. Compare an NDCS with a disjoint covering system and an ordinary distinct covering system.

### 2. Compression at one prime (10 points; Section 2, Lemma 3)

Take $D=\{6,18,54,15,45\}$ and $p=3$. Identify the marked moduli, compute $C_{3,j}(D)$, $c_3(D)$ and $T_3(D)$.

Then prove that $c_p(D)<1$ guarantees a lift for every first digit, and explain why the restricted system preserves coverage and nearly disjointness and has distinct moduli.

### 3. From one-prime compression to the main theorem (10 points; Theorem 1 and Corollary 2)

Reconstruct the induction proving Theorem 1 from Lemma 3 and Theorem 4. Why can the costs calculated on the predetermined sets $D_r$ bound the costs on the actual surviving sets? Explain how absent primes, the choice of compression order and the square-free hypothesis affect the argument. Does the theorem exclude arbitrary NDCSs?

## B. Structural reductions and case analysis (20 points)

### 4. Prime insertion and parity restriction (10 points; Section 3)

Prove that the prime-modulus insertion step preserves coverage and ND. Explain the parity restriction, including the consequence of $v_2(L)\le1$ for the possible sources of projected moduli. Why must the supports of doubled odd moduli intersect pairwise on the selected parity?

### 5. Ternary slices and intersecting lists (10 points; Sections 3 and 6)

When the modulus 3 is single on the odd side, describe the base list and extra lists $A,B,C$ on a selected ternary slice. Explain their intersecting-support constraints.

For an intersecting family without singleton supports containing at least three distinct two-element supports, classify the possible configurations of these pairs and prove the restrictions on every other support.

## C. Distortion, alignment and majorization (30 points)

### 6. The distortion method (10 points; Section 4)

Given a covered fraction $u$ of the new coordinate and a threshold $\delta\in[0,1/2]$, derive the distortion kernel, the resulting hit probability and the bound on the probability of a depth-$b$ prefix at prime $q$. Why are past marginals preserved? Why is a sum of stage bounds and the initial core contribution strictly below one sufficient to rule out coverage?

### 7. Alignment of earlier coordinates (10 points; Section 4.1)

Why is replacing prefix indicators by aligned nested indicators a comparison rather than an identity?

For $Z=z+\sum_\ell w_\ell I_\ell$, with $w_\ell\ge0$ and $\Pr(I_\ell=1)\le u_\ell$, prove the positive-part comparison using an event $E$ and a common uniform random variable. Explain the role of reverse coordinate order in applying the comparison to cylinder indicators.

### 8. Dyadic majorization and higher exponents (10 points; Section 4.2)

Explain why the completed support counts are separately affine in positive exponent-choice counts, and why mean-preserving rounding to adjacent powers of two yields an upper bound after applying an increasing convex positive-part function.

Explain why the current-stage prime-power sum uses $1/(q-1)$ for $q\ge17$, but $1/q$ for $q<17$. Why must the alignment step precede this summation?

## D. Computational and analytic bounds (20 points)

### 9. Core grids and convexity (10 points; Sections 5 and 6)

For a one-centre grid with $r$ remaining digits at the centre $p$, explain why at most $r$ distinct outside primes $q$ can occur alone with that centre in moduli $pq^b$.

Explain how the cap and the convex chord bound control the cumulative contribution across stages. Finally justify the convex average that reduces three extra lists to a single extra list with coefficient three.

### 10. Finite certificates and the infinite tail (10 points; Section 8)

Explain what must be established mathematically before finite computed upper bounds can be used to prove Theorem 4. Why must positive costs be rounded upwards and deductions downwards?

Explain the third-moment estimate controlling the infinite tail after $J$, including the exponent ensuring convergence. What does the maximum reported bound $0.998817789$ mean, and what does it **not** tell us about natural density or verification of the case analysis?

## Optional extension (unscored; Section 9)

Explain why a diagnostic upper bound greater than one when allowing a square at 13 is not a counterexample to NDCS nonexistence. Derive the signed independence-polynomial expression for the uncovered density of an ND assignment using inclusion–exclusion.

---

*AI disclosure: This educational assessment was prepared with AI assistance. It is a self-study assessment, not an external credential, independent mathematical peer review, or a new verification of the paper.*
