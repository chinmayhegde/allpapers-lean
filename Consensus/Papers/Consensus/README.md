# Collaborative Deep Learning in Fixed Topology Networks

[Original paper (2017)](https://arxiv.org/pdf/1706.07880) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#consensus) · [Declaration index](../../Inventory.md#consensus)

## The network recursion

[Mixing.lean](Mixing.lean) assumes a symmetric operator $0 ≤ P ≤ I$. It proves a strict gap on the range of $I-P$ via the compactness argument shared with Kaczmarz. The recursion $x_{n+1}=P x_n-α_n g_n$ gives a recurrence for the expected norm of $(I-P)x_n$. [Agreement.lean](Agreement.lean) bounds the distance to the stationary subspace for arbitrary starts and both fixed and diminishing schedules. For the connected doubly stochastic network the stationary subspace is the consensus space.

[Objectives.lean](Objectives.lean) proves a uniform Lyapunov lower bound for continuous coercive local losses. For sampled Lipschitz losses the Euclidean stack bound is the square root of the sum of squared Lipschitz constants. Lipschitz continuity of the mean alone does not supply a bound for each sample. Global Lipschitz continuity also precludes a positive global quadratic lower model on an unbounded line. The fixed-step convergence theorems only require an inequality along the trajectory.

## Repairs

- **Lemmas 5 and 6.** Finiteness of a weighted series does not justify pulling a supremum outside the series as a lower bound. The argument in [Mixing.lean](Mixing.lean) proves convergence directly, and obtains weighted summability by a separate squared-norm telescoping estimate. It makes no assertion that the ratio of disagreement to the step size has a finite supremum.
- **Theorems 3 and 4.** [Descent.lean](Descent.lean) proves that no fixed factor below one dominates all the proposed factors when the steps tend to zero. With $J(x)=⟨x,(I-P)x⟩/2$, changing $α_n$ to $α_{n+1}$ also adds $(1/α_{n+1}-1/α_n)E[J(x_{n+1})]$. [Lyapunov.lean](Lyapunov.lean) derives this term from the actual update. [Main.lean](Main.lean) retains that term, the varying smoothness constant and the exact products in the finite-horizon bounds. It recovers the fixed-step rates directly from the stated moment and smoothness inequalities.

## Scope and limitations

These stochastic calculations use a finite joint distribution over histories. The model assumes the required moment inequalities at each step. It does not infer them from arbitrary mini-batch implementations. The product estimate alone gives no general geometric rate for diminishing steps. The original asymptotic rates and the exact identification of the gap constant with the matrix's second eigenvalue remain open.

Build from the repository root with `lake build Papers.Consensus.Main`.

The SHA-256 digest of the consulted PDF is `df8be02959e3eac5e602a7b0446230ef725ad4d18e7afafd87e315862588ca38`.
