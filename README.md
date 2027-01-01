# Planar projections at half dimension

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/exceptional-directions/releases/tag/v1.0.1)

Let K be an analytic planar set of Hausdorff dimension t strictly between zero and two. The directions in which its orthogonal projection has packing dimension at most t/2 form a set of packing dimension zero. For fixed t, the bound tends to zero uniformly in K as the threshold decreases to t/2 from above. This answers the limiting part of a question of Orponen. The same estimate holds for measures of lower Hausdorff dimension at least t, even when each direction is tested on a different set of positive measure.

## Changes since [v1.0.0](https://github.com/macklpgr/exceptional-directions/releases/tag/v1.0.0)

Corrects the comparison with Wu to a lower bound, citing Theorem 1.13. Adds an explicit admissible choice of parameters and clarifies the Frostman exponent. The principal results are unchanged.

## Scope and verification

The paper addresses the limiting part of [Orponen’s Question 7.1](https://arxiv.org/pdf/1204.2121v3#page=41). It gives no sharp rate, countability conclusion or classification of all directions with a strict drop. The proof uses the cited incidence theorem of Ren and Wang as an external input. The argument has been checked by separate AI reviewers.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean verifies the finite incidence argument conditional on Ren and Wang’s theorem, the projection geometry, common strip selection and the final finite contradiction. The extension below adds the restrictions, rescaling and dimension arguments. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves Theorems 1 and 2 conditional on the Ren–Wang incidence input and, for analytic sets, the analytic Frostman principle. This includes the uniform margin, direction-dependent positive-mass witnesses and zero packing dimension at the half-dimensional endpoint. The external theorems and their translation into these hypotheses remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/exceptional-directions/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0.

The [Lean code](lean/LICENSE) is available under MIT.
