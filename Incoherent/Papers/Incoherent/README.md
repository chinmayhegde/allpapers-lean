# Signal Recovery on Incoherent Manifolds

[Original paper (2012)](https://arxiv.org/pdf/1202.1595) · [Index](../../README.md) · [Statement map](../../Coverage.md#incoherent) · [Declaration index](../../Inventory.md#incoherent)

The consulted PDF is arXiv:1202.1595v2, SHA-256 `4620ca85f84b09dca970dbec2f31caf8cceec9099d0f85614307f1022f54ea20`. Page numbers below refer to that PDF.

## From secants to the actual algorithm

[Secants.lean](Secants.lean) proves that the one-sided bound on normalized secants in Definitions 1–2 is equivalent to the homogeneous absolute inner-product bound. Reversing the endpoints gives the other sign. Definition 3 implies the squared sum-RIP inequalities, including coincident endpoints. [Main.lean](Main.lean) proves Lemma 1. [Dynamics.lean](Dynamics.lean) proves the exact coefficient ε/(2(1−ε)) in Lemma 2.

The older path estimates left projection comparisons and trajectory conditions to the caller. The new `run` implements Algorithm 1 from (0,0), using the same old residual for both updates. Index n denotes the returned pair after n updates. The printed loop runs once more but returns index T. `Project` enforces membership and (7) against every competitor. `Setup` requires the scaled transpose identity, sum RIP, incoherence and (8). `gram_scaled` supplies the identity using the finite-dimensional adjoint. The proof derives feasibility after one projection and all subsequent one-step hypotheses.

[Convergence.lean](Convergence.lean) proves the eventual 1.5ν maximum component error in Theorem 1. For nonempty compact models, `compact_precision` constructs exact projectors for all signals. The proof uses (8), a stronger restriction than the informal statement on p. 2. No origin assumption is needed for convergence.

## Two paper errors and checked repairs

[Counterexample.lean](Counterexample.lean) checks the model, projections, RIP, step and failures by rational arithmetic. Take the zero second model allowed on p. 7, first model {0,1}, target (1,0), Φx = 0.9x, δ = 0.19, ε = γ = 0. Condition (8) holds. Both models contain zero.

1. **Lemma 3, equation (9), and Theorems 2–3.** In the calculation leading to (14), the term with coefficient δ/(1−δ) switches from squared measurement difference to squared noisy residual. The latter can be smaller. With noise −0.3, z = 0.6. At zero the proxy is 54/119 < 1/2. Exact projection therefore returns zero forever. The squared measurement difference is 0.81 and the squared residual is 0.36. The printed α = 38/81 and C = 1/2 give a right-hand side strictly below the constant loss 0.18. With β = C/(1−α) = 81/86 and ν = 1/20, even the limiting squared residual exceeds β‖e‖² + ν. This also applies to Theorem 3 at γ = 0.
2. **Stopping time on pp. 7 and 11–12.** The proof bounds half the squared residual. Translating to the full square requires rescaling both the tolerance and the floor. Independently of the noisy example, take e = 0 and ν = ‖z‖²/2 > 0. The stated ceiling of log(‖z‖²/(2ν))/log(1/α) is zero for every 0 < α < 1. The returned initial residual squared is 2ν. Also, the numerical illustration δ = 0.5, ε = 0.05 on p. 7 lies outside (8).

The replacement keeps (8). Write B = (1−δ)(1−ε), O = 2δ+3ε+δε, N = 2ε(1+δ). By `spin_rate`, choose τ > 0 with (1+τ)(O+N) < B. Set D = B−(1+τ)N, q = (1+τ)O/D and

$$
c = \frac{B(\lVert e\rVert^2 + 2(1+\delta)\gamma) +
(O+N)(1+1/\tau)\lVert e\rVert^2}{D}.
$$

For the **full squared residual** R, `Setup.recurrence` proves Rₙ₊₁ ≤ qRₙ+c by comparing measurement differences to residuals plus noise at both steps. Here 0 ≤ q < 1. Theorem `Setup.from_iterate` proves Rₘ₊ₙ ≤ qⁿRₘ + c/(1−q) for any m ≥ 1, or m = 0 when both models contain zero. In the latter case R₀ = ‖z‖², and `Setup.stopping` gives the floor plus ν when n log(1/q) ≥ log(‖z‖²/ν) for q > 0. At q = 0 one update suffices by the geometric bound. Set γ = 0 for Theorem 2. These are revised guarantees with explicit constants.

## Sparse bases and random measurements

[Sparse.lean](Sparse.lean) derives doubled support sizes and energy identities from sparse membership and orthonormality. Lemma 4 follows for any mutual coherence bound μ. For finite bases a nearest sparse signal exists by minimizing over supports after orthogonally projecting on each. For any exact projectors and K₁+K₂ < 1/(11μ), identity sensing gives contraction factor 2μ(K₁+K₂) for the sum of component errors. Corollary 1 uses convergence as specified on p. 7. No finite support identification time is asserted.

[Random.lean](Random.lean) and [Nets.lean](Nets.lean) give a conditional version of Corollary 2. Cover each component's secant cone up to radius 1/√(1−ε) with radius r, 2r < 1. Incoherence controls the lengths of both components after normalizing their sum. Normalize the nonzero sums of net centers to get a 4r-net for the sum directions with at most the product cardinality. An operator norm cap K and 8K²r ≤ δ/2 extend distortion δ/2 on that net to RIP δ. A union bound controls failure of recovery simultaneously for all pairs, using outer measure.

With component cover sizes at most Xᵏ and Yˡ, cap failure probability ≤ p₀ and fixed-direction tail ≤ 2 exp(−cm), `manifold_bound` gives failure probability ≤ p₀ + exp(−t) when cm ≥ k log X + l log Y + log 2 + t. To obtain (21) one must still derive the cover sizes from manifold geometry, establish the cap and tails for an appropriately scaled Gaussian map, and justify the smallness condition. Unscaled independent standard normal entries give expected squared length m on a unit vector. A point cover alone also leaves arbitrarily short normalized secants uncontrolled.

Run `python3 scripts/check_paper.py` inside the Incoherent project to build and audit all modules.
