# Submitting to Hexagon

[Hexagon](https://hexagonmath.org) is a repository for mathematics that accepts AI-assisted work. It does not peer review. Acceptance is not a judgment of correctness.

## What Hexagon requires

- **Account.** Sign in with an ORCID iD. The submitter should be one of the named contributors. AI systems cannot be contributors.
- **Source.** pdfLaTeX source with a main `.tex` file. Hexagon compiles the PDF itself. `paper/main.tex` compiles with pdfLaTeX and needs no other files.
- **Supporting files.** Data and scripts go under `anc/` in a ZIP. Lean files are not accepted there.
- **Formalization links.** The dedicated field accepts only Mathlib, Palomar, prove2.me and Tau Ceti. Link this repository's Lean code from the comments instead.
- **Disclosure.** Two declarations are public on the listing. The first is the origin of the text: human, mixed, or no human author claimed. The second is how much a human has checked and understood: all, some, or none. "Some" requires a provenance statement.
- **Confirmations.** The submitter confirms correctness to the best of their belief, interest to the community, good-faith citations and the right to distribute the files.
- **Limits.** New accounts may deposit once per UTC day. A moderator screens each deposit, usually within 48 hours on weekdays.

## Steps

1. Run `python hexagon/build_package.py`. It writes `hexagon/dist/ndcs-exponent-compression-hexagon.zip` with `main.tex` and the programs and certificates under `anc/`.
2. Sign in at <https://hexagonmath.org/submit> and upload the ZIP. Choose `main.tex` as the entry point.
3. Fill in the fields from `metadata.draft.json`. Every field marked TODO is the contributor's decision.
4. Use the private compile preview and check the PDF before committing.

## Decisions for the contributor

- **Author line.** The author is Yu Hashimoto, linked through ORCID. All proofs were produced by OpenAI Codex Astra 6.3. Hexagon does not allow AI systems as contributors, so declare it under the computational tools and in the provenance statement.
- **Human understanding.** Choose all, some or none honestly. The paper's own provenance paragraph says that the case analysis and its translation into the computation still need independent review.
- **Suggested provenance text, if "some" is chosen.** "All proofs, the verification programs and the manuscript were produced by OpenAI Codex Astra 6.3. The statements, the reduction to Theorem 4 and the reproducibility of the finite computations were checked by the submitter. The case analysis of Sections 3 to 7 and the translation of the distortion comparison into the verification programs were developed with AI assistance and have not been independently reviewed. A Lean 4 formalization covers the definitions and the deduction of Corollary 2 from Theorem 4."
