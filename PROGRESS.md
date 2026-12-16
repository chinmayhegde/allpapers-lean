# Lean coverage progress

## 2026-12-15 · Incoherent

Base `52ecd611324a222f193e37fdc993fe2c6d5a0bd5` on `proofs/dudley-and-coverage`. Across 21 projects, open 89 → 88, partial 131 → 126, direct 32 → 35, corrected 14 → 17, refuted 3 unchanged.

- [Lemmas 2 and 4 and Corollary 1](Incoherent/Coverage.md) now match directly. Derived secant, support and energy bounds and constructed exact sparse projectors. Theorem 1 has the precision conclusion for Algorithm 1 under the additional condition (8).
- [Lemma 3 and Theorems 2–3](Incoherent/Papers/Incoherent/README.md) have checked corrections. Equation (14) drops a noise contribution. A scalar instance refutes (9) and the advertised constants at every step. The half-loss conversion also gives a zero-step counterexample. The new proof starts from a feasible iterate, uses both noise comparisons and handles inexact projections.
- Corollary 2 went from open to partial. The conditional result combines component secant nets, extends finite distortion to sum RIP and gives an explicit uniform failure bound. Gaussian normalization and tails, geometry-dependent cone cover sizes and the extra smallness requirement remain.
- [Clean Lean 4.19.0 audit](Incoherent/verification.txt) passed for 10 modules and 173 declarations with only the three allowed axioms. The root index and whitespace checks passed.

## 2026-12-15 · StructuredPhase

Base `610c3fd4abacad55a78a1068b99e6b5c3ec8f3f6`. Open 88 → 86, partial 126 → 126, corrected 17 → 19. Direct and refuted unchanged.

- [Theorems 3.1 and 4.1](StructuredPhase/Coverage.md) moved from open to partial. Proved support capture, spectral alignment, Gaussian power control and a combined bound conditional on individual fourth-moment tails. Derive those tails and a sharper block score concentration estimate to reach the stated initialization sample counts.
- [Appendix D](StructuredPhase/Papers/StructuredPhase/README.md) uses a false lower bound before (32). Lean checks the 16-coordinate example and a squared-score replacement. The probabilistic theorem remains unresolved.
- Theorems 3.2 and 4.2 now have corrected local formulations. One Gaussian event covers all subsequent iterations up to sign, with factor 0.85, radius 10⁻¹⁷, explicit sample size and exponential failure bound. Algorithm 5 uses L ≥ 4 for the printed residual, including L = 5, or L ≥ 1 with a warm residual. Both include the final refit.
- [Lean 4.19.0 audit](StructuredPhase/verification.txt) passed for 48 modules, 1,340 declarations and only the three allowed axioms. Root index and whitespace checks passed.

## 2026-12-16 · Tree

Base `83ad86c78e952c8e613d6fa828bf6de65ae6e94d`. Open 86 → 78, partial 126 → 125, direct 35 → 42, corrected 19 → 21, refuted 3 unchanged.

- [Lemmas 1, 2 and 4–8](Tree/Coverage.md) now match directly. Theorem 1 and Lemma 3 have corrected versions. The head proof captures half the optimal p-energy, caps oversized budgets and proves extension to exact width. A leaf separates clipped corners from forced jumps.
- [Theorem 7](Tree/Papers/Tree/README.md) has the stated tail factor with a corrected scan. Algorithm 3 skips a necessary zero-price row on a three-node instance. The batched sweep proves row and interval correctness. Corollary 1 and Theorems 2, 4–7 remain partial pending implementation and cost proofs. Theorems 3 and 8 remain open.
- [Lean 4.19.0 audit](Tree/verification.txt) passed for 14 modules and 403 declarations with only the three allowed axioms. Root index and whitespace checks passed.

## 2026-12-16 · LowRank

Base `e8e671dcd99ced7d39555ad69017d5bc0d21ba43`. Open 78 → 72, partial 125 → 127, direct 42 → 44, corrected 21 → 23, refuted 3 unchanged.

- [Lemmas 15 and 18](LowRank/Coverage.md) now match directly. Lemma 4 and Theorem 9 have [checked corrections](LowRank/Papers/LowRank/README.md). A diagonal projection refutes the tail-only bound and an allowed step gives ρ > 1. The PSD update contracts at m/M² with explicit oversampling under joint-space curvature.
- Theorem 5 and Corollary 7 gained joint projection and changing-score estimates. Theorems 6, 8 and 10 moved to partial. Rotated approximate directions, sensing RIP probability, covariance concentration and log-determinant domain control remain unresolved.
- [Lean 4.19.0 audit](LowRank/verification.txt) passed for 12 modules and 107 declarations using only the three allowed axioms. Root index and whitespace checks passed.

## 2026-12-16 · MatrixQueries

Base `e3c4eaabbc9ac4424690bf973db2a4b9a0c29abf`. Open 72 → 70, partial 127 → 125, direct 44 → 46, corrected 23 → 25, refuted 3 unchanged.

- [Claims 1 and 5](MatrixQueries/Coverage.md) now match directly. Independent sign products and scalar median estimates achieve the finite-family guarantee. The all-ones 2 × 2 matrix gives variance 48 against the claimed 16 in (24). The replacement bound preserves the rate.
- [Fact 1 and Claim 2](MatrixQueries/Papers/MatrixQueries/README.md) have corrected budgets. One sign column can fail surely under the printed log threshold. Theorem 3 gained right detection, left reuse, sampling without replacement and shrinkage. The adaptive loop and optimized cost remain partial.
- [Lean 4.19.0 audit](MatrixQueries/verification.txt) passed for 48 modules and 1,284 declarations using only the allowed axioms. The root index and whitespace checks passed.

## 2026-12-16 · Subspaces

Base `764964c2cbe436fa79f6aaa8a428a633ba8a9478`. Open 70 → 61, partial 125 → 123, direct 46 → 51, corrected 25 → 31, refuted 3 unchanged.

- [Theorem 10, Corollary 15 and Lemmas 20–22](Subspaces/Coverage.md) now match directly. Algorithms 1 and 2 have model-level proofs, exact call counts and explicit boosted recovery parameters. Theorems 5 and 17 still use a supplied positive-noise budget.
- [Checked corrections](Subspaces/Papers/Subspaces/README.md) cover the sign and domain failures in Theorem 9, Lemmas 12–13 and Claim 14, the two-line obstruction in Theorem 16, the penalty endpoint in Theorem 23 and the linear tour in Lemma 24. Theorems 6, 7 and 18 retain algorithmic gaps including the fast SVD and histogram oracles.
- [Lean 4.19.0 audit](Subspaces/verification.txt) passed for 42 modules and 1,346 declarations using only the three allowed axioms. The root index and whitespace checks passed.

## 2026-12-16 · ApproxModels and GAN

Base `5d8bdcaac951770a874c2dcc70a6d428cceb8c85`. Open 61 → 54, partial 123 → 118, direct 51 → 60, corrected 31 → 34, refuted 3 unchanged.

- [ApproxModels](ApproxModels/Coverage.md) now checks Lemmas 9–10, Theorem 11, Corollaries 12 and 19, Lemmas 31 and 33, Theorem 34 and Corollary 35 directly. Fact 4 has a domain repair. Theorem 13 can give a negative noise coefficient. Lemma 32 needs an unrestricted optimum and allows ties with crossings. Theorems 18 and 36 have oracle counts, with implementation costs remaining.
- [GAN Theorem 2.2](GAN/Papers/GAN/README.md) remains refuted. In addition to the positive-slack obstruction, zero slack and the printed operator ordering force p+q ≥ 1 on any range with two distinct outputs. Use the separate upper and lower secant conditions for a useful replacement.
- Lean 4.19.0 passed for [ApproxModels](ApproxModels/verification.txt) with 42 modules and 1,327 declarations and [GAN](GAN/verification.txt) with 43 modules and 1,211 declarations. Only the three allowed axioms appeared. Root index and whitespace checks passed.

For ApproxModels revisit RIP-1 median normalization, the CEMD head algorithm and flow implementation. For Subspaces connect cyclic windows to rectangle reconstruction.

## 2026-12-16 · Depth and Attention

Base `14236ee0fe8d8e012ea79f1ad7b140a5b1e77efe`. Open 54 → 45, partial 118 → 116, direct 60 → 69, corrected 34 → 36, refuted 3 unchanged.

- [Depth](Depth/Coverage.md) closes Lemmas 1–2, 5–9, 11 and 13. [Checked corrections](Depth/Papers/Depth/README.md) restore the first factor in Lemma 4 for the single-branch recurrence and swap the comparison targets in Lemma 10. Lemma 12(1) still needs the shorter printed time. Vector contraction and signed trajectories remain open.
- [Attention](Attention/Papers/Attention/README.md) proves the schedule in Appendix B misses pairs and verifies a replacement with both error types. Theorem 3 (ALT Theorem 6) stays partial pending the computational transfer and general parameter regime.
- Lean 4.19.0 passed [Depth](Depth/verification.txt) with 11 modules and 66 declarations and [Attention](Attention/verification.txt) with 6 modules and 144 declarations. Only the three permitted axioms appeared. The root index and whitespace checks passed.

All eight initially open projects have had a turn. Next revisit MatrixQueries adaptive sampling or the ApproxModels CEMD head algorithm. For Depth use the band estimate to derive Lemma 14 with a time controlled by the smallest target.

## 2026-12-16 · ApproxModels, CEMD recovery

Base `8d1d37269ce5d4c39f7f62cc89368275c62004f0`. Open 45 → 39, partial 116 → 117, direct 69 → 71, corrected 36 → 39, refuted 3 unchanged.

- [Theorems 18 and 26](ApproxModels/Coverage.md) now match directly. Masked reads and buffered indices give the boosting time bound. Completing overlapping paths proves head feasibility and a charging argument gives half the optimal mass.
- [Corrections to Theorems 23, 24 and 27](ApproxModels/Papers/ApproxModels/README.md) retain the linear term at B = k, require enough rows for exact completion and count the zero-budget state.
- Theorems 1 and 37 moved to partial. Fact 6 and Theorem 36 gained finite Gaussian sampling and full query bounds. Uniform ℓ₂ recovery includes noiseless convergence, with doubled head sparsity and an explicit row bound. RIP-1, general flow integrality, efficient solver time and control of intermediate dynamic ranges remain. Next rotate to MatrixQueries adaptive sampling or LowRank sensing concentration.
- [Lean 4.19.0 audit](ApproxModels/verification.txt) passed for 52 modules and 1,616 declarations with only the three permitted axioms. Root index and whitespace checks passed.

## 2026-12-16 · MatrixQueries, adaptive approximation

Base `689e34cdcd4a02dcfd37dad343f6d2232769d0e2`. Open 39 → 36, partial 117 → 117, direct 71 → 73, corrected 39 → 40, refuted 3 unchanged.

- [Theorem 3 and Claim 4](MatrixQueries/Coverage.md) now match directly. Proved adaptive sampling and selection with a shared left sketch, a right-query decision tree, explicit optimized widths and two-column Gaussian median initialization. Claim 3 remains partial at squared constants 6 instead of 2.
- [Theorem 1](MatrixQueries/Papers/MatrixQueries/README.md) has a checked correction. Algorithm 4 can return zero outside the family. Its proof also misses the terminal point and drops ε²/576. The revised search checks the final index and uses threshold 3+ε/5. The combined bound gives (3+ε)OPT with total failure at most δ.
- [Lean 4.19.0](MatrixQueries/verification.txt) passed for 62 modules and 1,510 declarations with only the three permitted axioms. Root index and whitespace checks passed. Next rotate to LowRank or Subspaces. For MatrixQueries check the dimension-dependent prefactor in Lemma 3 and adaptive Gaussian conditioning in Lemma 4.

## 2026-12-16 · LowRank, Gaussian precision estimation

Base `ae5739b15e9256f0de1636e7c820ea8b22d447ef`. Open 36 → 31, partial 117 → 118, direct 73 → 74, corrected 40 → 43, refuted 3 unchanged.

- [Lemma 17](LowRank/Coverage.md) matches directly. Proved the score derivative, Kronecker action, spectral bounds and the two-sided loss remainder on a positive spectral interval.
- [Lemma 16 and Theorems 10–11](LowRank/Papers/LowRank/README.md) have corrected versions. Proved the scaled Gaussian covariance and adaptive score estimates and exact PSD clipping convergence on one event. Checked scalar obstructions to scale-free concentration and global curvature, and corrected the eigenvalue addition step.
- Theorems 12–13 moved to partial. Signed aligned selection now has uniform curvature and minimum eigenvalue bounds. General approximate vectors, BKSVD and sensing RIP remain unresolved. Next rotate to Subspaces or Depth.
- [Lean 4.19.0 audit](LowRank/verification.txt) passed for 34 modules and 318 declarations with only the three permitted axioms. Root index and whitespace checks passed.

## 2026-12-16 · Subspaces, grid projections and RIP

Base `7321038538340a406f3a54d26721a8232c6f60e9`. Open 31 → 27, partial 118 → 120, corrected 43 → 45. Direct 74 and refuted 3 unchanged.

- [Lemma 25 and Theorem 26](Subspaces/Papers/Subspaces/README.md) have corrected proofs. A 3 × 3 center spike needs five pieces. Revised pruning retains s/m of the energy on ≤ 2s+4 pieces. The revised search preserves the 1−τ energy factor, 4αk/τ+4 budget and costs at most ⌈log₂(2d/τ)⌉+3 oracle calls. Total runtime remains open.
- [Theorems 8 and 28](Subspaces/Coverage.md) moved to partial. Strengthened Theorem 7. Proved simultaneous head and tail guarantees with a finite oracle, a quadratic refinement for overlapping rectangles and dense Gaussian RIP. Remaining targets include the cited 4k tiling refinement, fast oracle, fast embedding and Fact 11 spectral comparison.
- [Lean 4.19.0 audit](Subspaces/verification.txt) passed for 56 modules and 1,713 declarations using only propext, Classical.choice and Quot.sound. Root index and whitespace checks passed.

## 2026-12-16 · Series totals against 52ecd61

The 12 commits changed proofs in ten projects. Of 269 source labels, 32 → 74 direct, 131 → 120 partial, 14 → 45 corrected, 3 → 3 refuted and 89 → 27 open. Of the 62 newly mapped results, 22 are direct, 17 corrected and 23 partial. Of the original partials, 20 became direct and 14 corrected. Corrected results prove revised claims.

| Project | Open before → after | Partial before → after |
| --- | --- | --- |
| ApproxModels | 17 → 4 | 8 → 4 |
| Depth | 19 → 10 | 4 → 2 |
| Incoherent | 1 → 0 | 7 → 2 |
| LowRank | 11 → 0 | 3 → 6 |
| MatrixQueries | 14 → 9 | 3 → 1 |
| StructuredPhase | 2 → 0 | 2 → 2 |
| Subspaces | 15 → 2 | 7 → 7 |
| Tree | 10 → 2 | 7 → 6 |

Attention and GAN gained checks without label changes. The root index covers 21 projects, 743 modules and 20,404 declarations including generated helpers and repeated shared proofs. Each run rebuilt the projects it changed. Outstanding work includes the Depth and MatrixQueries arguments, geometric and probabilistic estimates, and algorithmic cost bounds. A successful audit checks the formal declarations, leaving source equivalence to the statement maps.
