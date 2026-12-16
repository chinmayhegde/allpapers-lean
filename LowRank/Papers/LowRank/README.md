# Fast Low-Rank Matrix Estimation without the Condition Number

[Paper](https://arxiv.org/pdf/1712.03281) · [Statement map](../../Coverage.md) · [Declarations](../../Inventory.md) · [Audit](../../verification.txt)

## Source check · 2026-12-16

The consulted PDF has SHA-256 digest `c0c8e6065bdde2e5e5f42f08eb4e6866ce5b68f1a371cef55a95070a9fdca184`.
The formalizations use real finite-dimensional spaces. [Columns](Truncation.lean) stores the images of an orthonormal input basis with the sum-of-squares Frobenius norm. Each single-step theorem can be read in the right singular basis of that step. For symmetric eigenvalue clipping, use the same eigenbasis on both sides. The statements quantify over the decompositions defining the operators. They do not compute an SVD or verify a numerical eigensolver.

## Lemmas 4 and 15 · pages 7 and 24–26

**Source issue.** Equation (18) gives an equality where von Neumann's trace inequality gives an upper bound. Already for the scalars 1 and −1, the inner product is −1 and the product of singular values is 1. Moreover, the sketch uses squared singular values as vector entries and presumes a common support. Definition 2 controls total residual energy and does not enforce coordinatewise ordering.

[Checked counterexample](Failure.lean) to Lemma 4 as quantified with Definition 2 alone. Take ε = 1/2, r = 25, k = 1, X = diag(5,1,…,1) of size 50, Y = diag(10,0,…,0). Project onto the last 25 coordinate directions. The rank test is 25 > 3. Every rank-at-most-25 competitor incurs squared loss at least 25 by the projection trace argument below. The chosen residual is 49 squared-norm units, below 2.25 × 25. Yet the squared distance to Y increases from 74 to 125. The proposed factor is 1 + 2/√12, strictly below 5/3, and 74 × 5/3 < 125. The witness is a legal choice at this input and can be extended by exact truncation elsewhere. It violates Definition 3. This does not settle the claim with both guarantees or the BKSVD implementation.

**Replacement and exact proof.** [spectral_bound](Oversampling.lean) retains an index set S of size r in a singular basis. For b = 1−ε > 0 require retained squared values ≥ bt and omitted ones ≤ t, with k ≤ b(r−k). This is a stronger alignment requirement. For b = 1, [exact_truncation](Oversampling.lean#L110) needs only r > k and proves the full factor in (17). The target has arbitrary columns in a k-dimensional subspace K. No alignment of its singular vectors with X is needed.

Write wᵢ = ‖P_K uᵢ‖² for each left singular vector. [Parseval twice](Truncation.lean#L21) gives Σwᵢ = k. Put w = Σ outside S of wᵢ. The retained error H is at least bt(r−k+w). For c = √k/(√b √(r−k)), completing a square on each discarded column bounds c times the increase in squared loss by c² times the discarded input error plus (c+1)tw. The latter term is at most 2c²H since c²b(r−k) = k and c ≤ 1+2c²b. This yields the multiplier 1+2c. Rank zero is handled separately. The proof still works if input columns are first projected onto a joint space containing K and the retained columns.

## Theorems 5 and 9 · pages 7–8, 12–13 and 26–28

**Formalization gap.** The original [maple_path](Main.lean) assumed projected gradient bounds and a tail estimate, with a fixed projected score at the target. The triangle comparison supplied only factor two in norm. [restricted_gradient](Descent.lean) now derives both inequalities from the two-sided loss remainder on the joint space J. Adding opposite inequalities gives monotonicity. Testing the upper bound at x−P_J(G(x)−G(y))/M and the lower bound there from y gives projected Lipschitz control. This argument avoids the asserted equivalence with the Hessian operator norm in (15).

[spectral_step](Descent.lean) forms J from the actual current, output and target column spaces, proves its dimension is at most 2r+k, and handles the projection of the full step onto J. For the approximate case this checks (3) for spectral selection under the preceding threshold condition. General rotated approximate vectors and randomized failure accounting remain open. For [positive_step](Rates.lean#L59), clipping negative eigenvalues before selecting r nonnegative modes also works. In those columns the PSD target has nonnegative diagonal, so zeroing a negative mode cannot increase error even after joint projection. Zero padding handles fewer than r positive modes.

**Step-size error.** [interval_failure](Rates.lean#L13) checks m = 1, M = 2, η = 1, r = 101, k = 1 and C = 3, with ε = 1/2 for Theorem 5. Both printed rank tests and intervals hold for their respective auxiliary parameters. The quadratic factor squared is 3, so ρ > 1 even before the projection penalty. This disproves the rate implication. It does not establish divergence of a particular statistical instance.

[contract_optimal and contract_rank](Rates.lean) give strict contraction at η = m/M² when 2c(M²−m²) < m². A sufficient budget is r > k + (4k/b)(M/m)⁴. Theorem 9 is classified as corrected for exact positive truncation with this budget at b = 1. The proof requires the remainder inequalities on every space of dimension at most 2r+k, including the extra test point. It does not infer them on the log-determinant domain from curvature only at the iterates. The precision proof below bypasses this extra test point using the inverse difference formula.

## Theorems 6, 8 and 10 and Corollary 7 · pages 10, 13 and 27–28

- [sensing_score](Scores.lean) substitutes the observations into the gradient formula of (4) with its 1/n normalization. The proof tests against the projected score itself and uses upper RIP there. The projection stays inside the argument. Equation (5) follows uniformly over spaces meeting that bound.
- [sensing_budget](Scores.lean#L93) checks (6) with zero initialization, varying spaces and the log budget log(‖L*‖/θ) ≤ (T+1)(1−ρ). It still takes a contracting recurrence and the RIP event as inputs.
- [sensing_curvature](Curvature.lean) subtracts a quadratic from the scalar primitive, uses convexity and applies the same argument to its negative. Summing the two bounds gives the exact loss remainder constants μ₁(1−ω) and μ₂(1+ω) on the normalized two-sided RIP event. The rank condition for subsequent contraction is separate. The random Fourier/Hadamard design and sample probability are unproved.
- [covariance_score](Scores.lean#L29) proves the deterministic implication in (10). A squared transpose operator bound D gives projected squared Frobenius norm at most dim(J)D, hence the constant √3 c₁ on the event of Lemma 16. The Gaussian argument below supplies that event with the covariance scale explicit.

## Lemma 18 · page 28

[weyl](Weyl.lean) proves each inequality in the maximum for arbitrary ordered singular systems of A and A+B. A nonzero vector exists in the intersection of the leading i+1 right directions of one operator and the trailing n−i of the other, with zero-based indices. Parseval and the triangle inequality bound the one-sided difference. Swapping operators gives the absolute value. No simplicity or invertibility is needed.

## Precision estimation · 2026-12-16

Rechecked [equation (8) and Theorems 9–13](https://arxiv.org/pdf/1712.03281#page=12) and [the appendix through (32)](https://arxiv.org/pdf/1712.03281#page=28) against the digest above. Write S for the known matrix, U for the PSD target, k for its column rank, A = S + U and Σ = A⁻¹. Matrix norms below are spectral unless marked F.

### Lemma 17 and the domain in Theorems 11–12

[Likelihood](Likelihood.lean) differentiates det(I+tD) by the permutation expansion. A nonidentity permutation moves at least two indices, so its product still has a zero factor after one derivative. Factoring out the precision matrix gives the derivative of (8) in direction D as tr(D(C−A⁻¹)). This is the Frobenius pairing on symmetric directions. Differentiating the score gives A⁻¹ D A⁻¹. [Hessian](Hessian.lean) identifies this action entry by entry with A⁻¹ ⊗ A⁻¹ in paired indices and proves the two matrix inequalities by completing squares and factoring positive tensors. The interval is aI ≼ A ≼ bI with a,b positive. These are the natural positive endpoints for the precision problem.

**Source error.** The appendix preceding Lemma 17 asserts global strong convexity. Definition 1 quantifies over pairs of low-rank points. A rank bound alone permits arbitrarily large positive eigenvalues. [The scalar counterexample](Domain.lean) uses S=1, L₁=0, L₂=4/m, any C and any proposed m>0. The remainder is t−log(1+t) < mt²/2 at t=4/m. Thus even feasible PSD points break the global lower bound.

**Repair.** [Segment](Segment.lean) proves both remainder inequalities on the whole spectral interval, with m=1/b² and M=1/a², by restricting to each chord and subtracting the appropriate quadratic. [Sandwich](Sandwich.lean) proves the Lipschitz bound directly from A⁻¹(A−B)B⁻¹. [LocalStep](LocalStep.lean) adds opposite lower inequalities for strong monotonicity and compresses both gradients. This avoids evaluating the loss at an arbitrary point in a joint linear space, where the log determinant may be undefined.

### Lemma 16 and Theorem 10

[empirical](GaussianScore.lean) uses n independent standard real Gaussian rows multiplied on the right by the symmetric square root of Σ. The sample covariance is XᵀX/n, without empirical centering. [Projections](Projections.lean) proves the independent scalar projection law by characteristic functions. [Moments](Moments.lean) integrates the exponential square under that law. These parts and [the packing argument](../Ball.lean) reuse the independent ApproxModels proofs locally.

For n ≥ p and s=√(p/n), [Whitened](Whitened.lean) uses tilts ±s/4 at thresholds 1±24s. Each tail costs at most exp(−5p). [Net](Net.lean) uses polarization on the unit ball with mesh 1/8, losing a factor four. There are at most 32ᵖ tests. [Covariance](Covariance.lean) gives

‖C−Σ‖ ≤ 96 ‖Σ‖ √(p/n)

except on a set of measure at most 2 exp(−p). [gaussian_score](GaussianScore.lean) then gives (10) with c₂ = 96√3 ‖Σ‖ simultaneously for every joint space of the stated ranks. No independence between a chosen subspace and the sample is needed.

**Scope of correction.** Lemma 16 says “constant” and Theorem 10 says “absolute constant.” The former can allow dependence on Σ. Neither a uniform scale bound nor the sample floor n ≥ p is explicit in the lemma. [Scale](Scale.lean) rules out a scale-free reading of the covariance estimate. For p=n=1 and variance v, the error is v|Z²−1|. As v increases its probability of exceeding any fixed c tends to one since the Gaussian has no atoms at ±1. This tests the covariance premise, not the full rank and algorithm assumptions of Theorem 10. A fixed cap on ‖Σ‖ gives an absolute projected bound for the capped class. Both labels are classified as corrected.

### Theorems 9 and 11–13

**Source proof issues.** In (25) and (29), the first equality for the largest eigenvalue needs ≤. For S=diag(2,1) and L=diag(0,1) the two sides are 2 and 3, as checked in [Domain](Domain.lean). Theorem 11 and its proof use different rank symbols inside the upper spectral bound. We use k from ‖U‖F ≤ √k ‖U‖. The recurrence used to bound the iterates itself needs curvature. In (30) the lower bound is also invoked before controlling the negative eigenvalues. Equation (32) alone justifies the full radius as slack and cannot justify every smaller positive slack.

**Checked replacement.** Suppose lI ≼ S ≼ uI with l>0. Choose δ, put d=(1+√k)‖U‖+δ, b=u+d, and set a=l for PSD clipping or a=l−d>0 for signed selection. Let γ=1 for exact clipping and use γ=1−ε for aligned approximation. A sufficient rank budget is

r > k + (4k/γ)(b/a)⁸.

Use η=m/M², ν=√(1+2√k/(√γ √(r−k))) and ρ=ν√(1+M²η²−2mη). [eighth_power](Precision.lean) verifies ρ<1. In addition to n ≥ p and n>0, require νηD/(1−ρ) ≤ δ with D=96√3 ‖Σ‖ √(rp/n). For δ>0 this is an explicit lower sample budget n ≥ rp (96√3 ‖Σ‖ νη/((1−ρ)δ))². A big-O upper bound alone would not enforce it.

[Rotate](Rotate.lean) and [Selection](Selection.lean) allow a different right basis at each step. They preserve Frobenius error and commute the basis change through the joint projection. [Iterates](Iterates.lean) proves the invariant by induction from zero. The current interval and the target suffice for one step. The resulting error at time t is bounded by

ρᵗ ‖U‖F + (1−ρᵗ) νηD/(1−ρ).

This implies ‖Lᵗ‖ ≤ d and puts S+Lᵗ back in the interval, simultaneously at every step on the same Gaussian event.

- [exact_precision](ExactPath.lean) handles every path of exact positive eigenvalue truncations, including ties and zero padding. [Clipping](Clipping.lean) proves PSD feasibility, the rank budget for each output and the tail comparison. The theorem uses the actual precision score, without assuming the recurrence. This is the corrected Theorem 11 and strengthens the earlier Theorem 9.
- [signed_precision](Signed.lean) permits negative eigenvalues. It gives λᵢ(Lᵗ) ≥ −d for every i,t, including the choice δ=νηD/(1−ρ) when positive and consistent with the budget. It assumes k ≤ γ(r−k) and a selection in an exact eigenbasis with retained squares ≥ γτ and omitted squares ≤ τ. This is an aligned variant. The proof does not derive those hypotheses from BKSVD, verify (11)–(12) as printed, or establish the runtime. Theorems 12 and 13 remain partial.

The path results quantify over exact mathematical decompositions satisfying the specified update at each step. They do not construct a numerical eigensolver.

Run `python3 scripts/check_paper.py` from the LowRank folder.
