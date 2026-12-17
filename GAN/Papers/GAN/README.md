# Solving Linear Inverse Problems Using GAN Priors: An Algorithm with Provable Guarantees

[Original paper (2018)](https://chinmayhegde.github.io/assets/papers/ganICASSP18.pdf) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#gan) · [Declaration index](../../Inventory.md#gan)

**Theorem 2.2 is false as printed.** The Lean development proves a counterexample and a corrected guarantee. This review covers the noiseless theory in the five-page ICASSP paper, including the unnumbered rate claim. Experimental observations and background citations are outside the proof claims.

## Source comparison

| Original location | Lean result | What was checked |
| --- | --- | --- |
| Section 1, linear convergence and iteration count | [linear_rate](Rate.lean) | For zero slack, a logarithmic budget with explicit dependence on the contraction factor, signal and target error suffices. |
| Equation (2.1) | [unique_recovery](Rate.lean) | With positive lower constant and zero slack the true feasible signal is the unique minimizer. |
| Algorithm 1 and Sections 2.3–2.4 | [algorithm1](Algorithm.lean) and [nearest](Recovery.lean) | The recursively defined sequence starts at zero. Every next iterate has a latent minimizer implementing the stated projection when the range is closed and contains zero. |
| Differentiability and projection | [nonattainment](Algorithm.lean) | The smooth generator $G(t)=e^t-1$ contains zero in its image yet has no closest output to $-1$. |
| Definition 2.1, equations (2.2)–(2.4) | [loss_identity and projected_loss](Algorithm.lean) | The residual identity, projection inequality and combined bound hold, including an optional certified squared projection error. |
| Section 2.5, substituting S-REC | [inexact_step](Algorithm.lean) and [approximate_iterations](Rate.lean) | Slack and squared projection error contribute separate terms to the floor. |
| Theorem 2.2 and (2.6) | [theorem22_refuted](Refutation.lean) and [zero_slack](Algorithm.lean) | The original probability conclusion fails. The replacement uses zero slack, well-defined exact projection and the original step interval. |
| Finite accuracy and simultaneous random events | [finite_error, theorem22 and gaussian](Recovery.lean) | The bound holds for every iteration. Failure probabilities add without independence. A finite subspace cover gives a sufficient Gaussian event. |

## Counterexample with an independent Gaussian draw

Write $s=(1+\sin t)/2$ and $a=2s-1$. The [generator](Curve.lean) is $G(t)=rs(a,1-a^2,0)$ for $r>0$. The target is $(r,0,0)$. The range is compact and contains zero. For the scaled iid Gaussian $2×3$ matrix choose a finite operator norm quantile $ρ>0$ with failure probability at most $1/10$. Set $γ=32ρ^2$ and $δ=4γr^2$. The squared S-REC holds for every matrix since the diameter is at most $2r$.

On the norm event, the gradient point from zero has nonnegative first coordinate and norm at most $r/32$. Its unique closest output is zero. [Induction](Obstruction.lean) proves that all iterates stay there for every allowed step size. The target, generator and threshold are fixed before sampling. The convergence probability is at most $1/10$ while the printed guarantee requires at least $9/10$. Taking $r$ small meets any positive absolute slack cap. The example uses slack large relative to the squared diameter times $γ$.

## Corrected statement

Let $β=1/η$ and $q=β/γ-1$. Under lower and upper squared secant bounds with $0<γ≤β<2γ$, exact projection onto a closed range containing zero gives

$$
γ\|x_n-u\|^2 ≤ q^n\|Au\|^2+(1-q^n)\frac{βδ}{2γ-β}+δ.
$$

Exact convergence follows for $δ=0$. For squared projection error at most $ε$, replace the middle fraction with $(βδ/γ+βε)/(1-q)$. The paper describes a finite inner gradient loop empirically. It provides no uniform projection certificate for that loop. The exact projection theorem concerns Algorithm 1 as written.

## Why setting δ to zero alone is insufficient · 2026-12-16

The statement on page 3 assumes ρ² ≤ γ. On page 4 the proof discards the additive δ/(ηγ) term before (2.6). A small fixed term does not vanish under iteration. The positive-slack counterexample above applies even with arbitrarily small absolute tolerance.

There is a second issue. For any two distinct fixed outputs with difference v, setting δ = 0 while retaining the operator bound forces

$$
γ‖v‖² ≤ ‖Av‖² ≤ ρ²‖v‖² ≤ γ‖v‖².
$$

[Boundary.lean](Boundary.lean) proves that this equality has probability zero for the stated Gaussian matrix at every positive measurement count. Normalize v and use the independent Gaussian law of the scaled measurements. Conditional on the other coordinates, the first Gaussian coordinate has at most two possible values on a fixed squared-norm level set. Fubini gives measure zero. Thus `zero_slack_obstruction` forces p+q ≥ 1 for a nontrivial range. The conditional implication in `zero_slack` is valid but cannot yield a positive Gaussian probability guarantee with this ordering.

The useful replacement is [theorem22 and gaussian](Recovery.lean). Control only the secants with upper constant β < 2γ. For the Gaussian specialization a finite subspace cover and distortion below 1/3 suffice with the explicit failure bound there. These are stronger geometric requirements than differentiability. The result concerns the theoretical guarantee. It does not test the reported experiments.

Build from the repository root with `lake build Papers.GAN.Main`.

The SHA-256 digest of the consulted PDF is `e5ae8350475b0db67db095a7cf3e389eb71072a81e4f443d0c3794e854f92272`.
