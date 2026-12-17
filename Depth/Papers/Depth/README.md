# Implicit Sparse Regularization: The Impact of Depth and Early Stopping

[Original paper (2021)](https://arxiv.org/pdf/2108.05574) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#depth) · [Declaration index](../../Inventory.md#depth)

## Coherence, noise and early stopping

Lemma 1 gives the row estimate from entry bounds. Lemma 3 uses [Noise](../Noise.lean) to derive simultaneous coordinate tails for independent sub-Gaussian noise and normalized columns. The parameter in the moment generating function is a variance proxy. The deterministic proof also includes a noisy growth window and an off-support estimate.

## Appendix A.3, Lemma 2 and the growth argument of Lemma 5

The normalized Gram error on any row is at most kμR for a k-sparse vector of coordinate bound R. A separate potential argument for a positive latent coordinate u bounds its growth under u′ ≤ u(1+B uᵏ). The early stopping window follows by induction.

## Appendix A.3 and B.1

[Bounds](Bounds.lean) forms the averaged Gram matrix from actual columns of squared norm $n$ and proves Lemmas 1–2 in the infinity norm. For Lemma 1 choose the entire support. The sparse estimate requires no upper bound on the coherence parameter. The earlier proof stopped at row inequalities.

Lemma 4's product starts at 1 and drops the first factor. In the single-branch setting (15) take identity Gram, target $(1,0)$, noise correlations $(0,1/8)$, $N=3$, $α=1/4$, $η=1/24$. The off-support iterate starts at $1/64$, stays at most $1/8$, and increases strictly on the first step, when the printed product is empty. The perturbation has magnitude at most 1. `omitted_first` checks this scalar trajectory. `leak` proves both the one-step inequality and the product from 0 through $t-1$ for the off-support recurrence used in the proof. Equation (14) itself has two channels. One cannot substitute their difference for a single channel in that recurrence. This correction covers (15) only.

Lemma 5 now takes the actual perturbed scalar recursion. It proves positivity inside the window from the step bound. For $k=N-2$ and $r=k/N$, the reciprocal $1/x^r$ falls by at most $2kNηB$ per step. This suffices at the printed time and square-root threshold, without assuming future positivity.

## Appendix B.2, scalar dynamics

Write $a=x^*>0$, $c=2Nη$, $r=(N-2)/N$, and $Q(v)=Ncvv^r$. Then $Q(a)=2N^2ηa^{(2N-2)/N}$. All time and step comparisons use these substitutions with positive denominators cleared. The analysis uses $N≥3$ and positive step sizes, and allows zero step where strict progress is unnecessary.

- [Scalar](Scalar.lean) and [Convergence](Convergence.lean) prove Lemmas 6–7. Bernoulli inequalities in both directions keep the iterate on its initial side. Below the target the printed limit gives $Q(a)≤N/(2N-2)≤1$, and above it gives $Q(a)≤1/3$. On the lower half-neighborhood the exponent per step is at least $Q(a)/4$, on the upper side at least $Q(a)$. The respective halving times require $tQ(a)≥4$ and $tQ(a)≥1$.
- [Hitting](Hitting.lean) proves Lemmas 8–9. Before the midpoint the potential drops by at least $kca/3$. The paper's small-initialization step bound is $2kca^{2+r}≤x_0$. The residual potential pays for one fractional transition step, so taking the floor of the first time budget preserves the sum of real budgets in Lemma 9.
- [NoiseBand](NoiseBand.lean) corrects the swapped $+$ and $-$ targets before Lemma 10. With $N=3$, $a=x_0=1$, $B=1/5$, $η=1/72$ and zero error, the trajectory labeled upper is strictly below the actual first iterate and the other is strictly above. The comparison uses $a-B$ below and $a+B$ above. It proves order in both input and target under the printed budget. Lemma 11 follows independently at the larger step bound, including strict progress outside the band.
- [BandRate](BandRate.lean) bounds the excess $(|x_t-a|-B)_+$ by its initial value times $\exp(-tQ(a)/L^2)$ whenever $a/L≤\min(x_0,a-B)$ and $x_0≤6a/5$. Lemma 12(1) states $tQ(a)≥4$ but the proof uses $25/2$. Lean establishes the latter with $L=5/2$. The shorter time remains unresolved. Part (2) holds at the stated 8 with $L=2$, without imposing the incompatible earlier cap $x_0≤a+B$.
- Lemma 13(1) follows with $L=5/4$. [Overall](Overall.lean) proves (2) by comparing to the noiseless $a-B$ trajectory. Once the noisy iterate exceeds that target it cannot fall below it. Both parts use $B≤a/5$, $Q(a)≤1/3$ as in Lemma 11. The second budget is $(75/8)\log(|x_0-a|/ε)/Q(a)+15/(4kca x_0^r)$, with no extra initialization-dependent step restriction.

## Scope and limitations

The full coupled positive and negative iterates, support induction, vector transition times and final statistical estimation guarantees remain open.

Build from the repository root with `lake build Papers.Depth.Main`.

The SHA-256 digest of the consulted PDF is `5f92f3e3cbfbdfd1bf6d2b2d587af9c7eb3d9550d38dcec342dfcac6311a0c70`.
