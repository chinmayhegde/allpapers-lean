# Lean coverage progress

## 2026-12-15 · Incoherent

Base `52ecd611324a222f193e37fdc993fe2c6d5a0bd5` on `proofs/dudley-and-coverage`. Across 21 projects, open 89 → 88, partial 131 → 126, direct 32 → 35, corrected 14 → 17, refuted 3 unchanged.

- [Lemmas 2 and 4 and Corollary 1](Incoherent/Coverage.md) now match directly. Derived secant, support and energy bounds and constructed exact sparse projectors. Theorem 1 has the precision conclusion for Algorithm 1 under the additional condition (8).
- [Lemma 3 and Theorems 2–3](Incoherent/Papers/Incoherent/README.md) have checked corrections. Equation (14) drops a noise contribution. A scalar instance refutes (9) and the advertised constants at every step. The half-loss conversion also gives a zero-step counterexample. The new proof starts from a feasible iterate, uses both noise comparisons and handles inexact projections.
- Corollary 2 went from open to partial. The conditional result combines component secant nets, extends finite distortion to sum RIP and gives an explicit uniform failure bound. Gaussian normalization and tails, geometry-dependent cone cover sizes and the extra smallness requirement remain.
- [Clean Lean 4.19.0 audit](Incoherent/verification.txt) passed for 10 modules and 173 declarations with only the three allowed axioms. The root index and whitespace checks passed.

Next turn for open labels goes to StructuredPhase, Theorems 3.1 and 4.1. Then rotate through Tree, LowRank, MatrixQueries, Subspaces, ApproxModels and Depth. Also revisit partial-only papers as prerequisites allow.
