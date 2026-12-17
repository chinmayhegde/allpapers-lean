# Fast, Sample-Efficient Algorithms for Structured Phase Retrieval

[Paper](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf) · [NeurIPS supplement with proofs](https://proceedings.neurips.cc/paper/2017/file/c3a690be93aa602ee2dc0ccab5b7b67e-Supplemental.zip) · [Statement map](../../Coverage.md) · [Inventory](../../Inventory.md)

## Initialization · Theorems 3.1 and 4.1

The row entries in `r` are independent standard Gaussians. The library map Φ is the paper's A/√m. Thus `amplitudes r x` is the paper's y/√m, its norm is φ, and its squared entries already supply the 1/m factor in each covariance sum. [Initialize](Initialize.lean) defines both algorithms using only rows and normalized magnitudes. The support and unit leading vector exist for any finite nonempty family of nonempty supports. All maximizers are covered, including ties. The weighted covariance is positive semidefinite by its sum-of-squares form. We use the maximizing unit Rayleigh vector formulation.

- [Selection](Selection.lean) uses p = 1 for the sum of the selected diagonal entries. A uniform marginal error η costs at most sη in missed energy. For p = 2 it maximizes the sum of their squares over unions of k disjoint blocks. [Families](Families.lean) proves the corresponding sum of squared block norms identity. Squaring each nonnegative block norm preserves top-k rankings.
- [Spectral](Spectral.lean) tests the leading vector against the normalized restriction of the signal, handling zero restriction separately. If the missed energy is ≤ b and the Rayleigh error on the selected sphere is ≤ a, the squared error modulo sign is at most 2|φ²−‖x‖²| + 8(b+a). This bypasses an eigenvector perturbation theorem and works with either orientation.
- [Entries](Entries.lean) expands the empirical and population forms. For E = ‖x‖² and 0 < α ≤ 1, uniform entrywise deviation ≤ αE/(4s) from E I + 2xxᵀ suffices for both selection and spectral control on **every** candidate support. This avoids treating the support selected from the same data as fixed. When the power error is also ≤ αE the squared distance is ≤ 18αE.
- [Pipeline](Pipeline.lean) combines the two stages on one draw. Given an upper bound u on each individual entry's failure probability, the initialization contribution is ≤ n²u + 2 exp(−mα²/32). The power tail is proved in Lean. Add `penalty` for the descent event and impose 18α ≤ radius² for the joint theorem. The initialization analysis assumes x ≠ 0 and s > 0.

**Remaining gap.** We have yet to prove the requisite Gaussian fourth-moment concentration. In particular the entrywise reduction may lose the factor b in the block case. The separate `Moments` interface also admits a direct aggregate score estimate. Neither the 1−8/m claim at Cs² log(mn) nor its block counterpart at C(s²/b) log(mn) is certified.

## Appendix D, immediately before (32)

The argument uses a lower bound √b(E−t) + 2‖x_block‖² for a block norm. The triangle inequality gives an upper bound of this form on the comparison vector for E ≥ t. The lower bound can fail even at population marginals. In `threshold_failure` a single block has b = 16 and coefficients 1/4. Its energy is 1 and every population diagonal is 9/8. At the prescribed √b t = 1 the proposed lower bound is 5 while the actual norm is 9/2. `block_failure` gives another scalar example with unequal energies. These counterexamples concern the proof step. They do not refute the probabilistic initialization theorem.

The repair is an exact expansion. For any support T,
$$
\sum_{j\in T}(E+2x_j^2)^2=|T|E^2+4E\lVert x_T\rVert^2+4\sum_{j\in T}x_j^4.
$$
On comparing a true support with the chosen support of equal size, the fourth-power difference is nonnegative. Thus a uniform absolute score error ≤ 2Eη bounds the missed energy by η. See `pop_two` and `block_capture`.

## Descent · Theorems 3.2 and 4.2

The earlier [Main](Main.lean) supplied a single Gaussian update and an iteration conditional on phase estimates. It omitted the final refit and did not propagate sign-invariant distance on the Gaussian event. [Descent](Descent.lean) uses the existing sign convention sign(0) = +1, recomputes signs at each outer step and keeps them fixed throughout the inner solve. The estimates hold for arbitrary exact maximizing supports, least-squares solutions and pruning ties, using full model supports with zero padding as needed.

**Algorithm 5 and Appendix E.** Line 1 initializes the residual to u even though the iterate starts at v. The usual residual for the warm-start proxy is u−Φv. The two proxies can differ even for identity sensing and a perfect nonzero start. We handle both.

1. With the printed residual, the merged support contains the old estimate, so the first pruned error is at most 2.3 times the starting error without requiring proxy accuracy. Three more iterations, each bounded by half the previous error plus 0.225 times the starting error, bring the ratio below 0.725. Any L ≥ 4 works. `five_passes` explicitly constructs the L = 5 schedule discussed after (37).
2. With the warm residual, any L ≥ 1 gives ratio at most 0.725. The final least-squares refit in either case gives at most (0.725 + 1.05 × 0.03)/0.9 < 0.85. `run_exists` constructs infinite trajectories for prescribed positive inner lengths using the warm variant.

For each fixed target, one event handles both x and −x, every model start within 10⁻¹⁷‖x‖ modulo sign, and every subsequent adaptive iterate. The bound is stepwise with factor 0.85 and geometric with factor 0.85ᵗ. This is an explicit local formulation of the descent statements. It does not condition the Gaussian law on successful initialization. The paper's illustrative radius 0.012 is outside this proof. We classify the results as corrected because the basin and halting assumptions are explicit, without asserting a failure of the published descent rates.

[Rates](Rates.lean) and [Families](Families.lean) prove failure probability strictly below exp(−m/200000000) whenever

$$
\log 8 + 4k(1+\log(N/k)) + 4s\log 40000 < m/200000000.
$$

Use N = n and k = s for ordinary sparsity, or N disjoint blocks of width b with s = kb. For a partition N/k = n/s. This gives the block order s + (s/b) log(n/s) and the sparse order s log(en/s), including the dense endpoint. The constants are conservative.

## Reproduction

Run `python3 scripts/check_paper.py` inside StructuredPhase. The paper PDF has SHA-256 `01c6b69a38dc07603accd2a74748465c3cdfea687300a598db8b27d9c9856f2b`. The extracted supplement PDF has SHA-256 `3b1ee228c1fb9b88c75bb1334292a7ee14b871d561cc73ad9465221a05e452d1`.
