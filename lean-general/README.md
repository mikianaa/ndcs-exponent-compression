# Weak squarefree noncoverage

A separate Lean library for the squarefree generalization. The existing NDCS library is reused at the public commit `8101b0d33620dbfe5cfcf726235bda75b49ec4dd` to preserve the previously checked dependency and toolchain. The main branch of this repository is unchanged.

For a finite family of distinct squarefree moduli greater than one, if classes with nontrivial gcd dividing 30 are disjoint, then the family does not cover the integers. The stronger rank-limited theorem tests this condition only when one of the moduli has at most three distinct prime factors greater than five.

- `NDCSGeneral.weak_squarefree_noncoverage`
- `NDCSGeneral.gcd30_squarefree_noncoverage`
- `NDCSGeneral.weak_intersection_verified`

The proof uses prime insertion, CRT parity and ternary slices, support classification, distortion estimates and exact finite certificates. See `NDCSGeneral/Verified.lean`, `LocalCondition.lean`, `Mixed7Routing.lean` and their dependencies. This is the squarefree result only; no non-squarefree extension is included. The Lean code was developed with AI assistance; independent human review is still needed.

## Reproduce

With Lean 4.30.0, from this directory:

```sh
lake exe cache get
lake build NDCSGeneral
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
```

CI checks the build and the transitive axioms of the four theorem interfaces against the standard Lean axioms.
