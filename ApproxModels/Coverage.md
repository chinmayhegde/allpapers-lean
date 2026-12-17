# Statement map

## ApproxModels

[Approximation Algorithms for Model-Based Compressive Sensing](Papers/ApproxModels/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 3](https://arxiv.org/pdf/1406.1579#page=3) | partial | [all_steps](Papers/ApproxModels/Sampling.lean#L76) | ℓ₂ uniform-in-time AM-IHT estimate including noiseless convergence under explicit joint RIP and boosting conditions. ℓ₁ and efficiency remain |
| [Fact 4 · p. 7](https://arxiv.org/pdf/1406.1579#page=7) | corrected | [fact4](Papers/ApproxModels/CoSaMP.lean#L16) | All three bounds on the column submatrix domain. Ambient x has the wrong dimension |
| [Fact 6 · p. 8](https://arxiv.org/pdf/1406.1579#page=8) | partial | [sample_ok](Papers/ApproxModels/Sampling.lean#L40) | Normalized iid Gaussian matrices with explicit dimension, cover count and failure probability. General sub-Gaussian case remains |
| [Lemma 9 · p. 11](https://arxiv.org/pdf/1406.1579#page=11) | direct | [lemma9](Papers/ApproxModels/Supports.lean#L89) | Joint RIP restricted to actual residual and head supports, for every AM-IHT iterate |
| [Lemma 10 · p. 11](https://arxiv.org/pdf/1406.1579#page=11) | direct | [lemma10](Papers/ApproxModels/IHT.lean#L40), [cleaned](Papers/ApproxModels/IHT.lean#L28) | Equation (9) on the actual head support, including the printed noise coefficient |
| [Theorem 11 · p. 13](https://arxiv.org/pdf/1406.1579#page=13) | direct | [theorem11](Papers/ApproxModels/IHT.lean#L82), [ihtRun](Papers/ApproxModels/Supports.lean#L31) | Algorithm 1 and the stated one-step constants on their real domain with nonnegative oracle factors |
| [Corollary 12 · p. 14](https://arxiv.org/pdf/1406.1579#page=14) | direct | [recovery](Papers/ApproxModels/IHT.lean#L119), [contracts](Papers/ApproxModels/IHT.lean#L105) | Printed ceiling and all later iterates for positive noise under contraction |
| [Theorem 13 · p. 15](https://arxiv.org/pdf/1406.1579#page=15) | corrected | [theorem13](Papers/ApproxModels/CoSaMP.lean#L56), [negative_beta](Papers/ApproxModels/CoSaMP.lean#L92) | Algorithm 2 with merged least-squares fit. Requires positive capture, absent from the printed statement |
| [Fact 15 · p. 17](https://arxiv.org/pdf/1406.1579#page=17) | open | — | — |
| [Lemma 16 · p. 18](https://arxiv.org/pdf/1406.1579#page=18) | open | — | — |
| [Theorem 17 · p. 18](https://arxiv.org/pdf/1406.1579#page=18) | open | — | — |
| [Theorem 18 · p. 20](https://arxiv.org/pdf/1406.1579#page=20) | direct | [theorem18](Papers/ApproxModels/Access.lean#L66), [simulate](Papers/ApproxModels/Access.lean#L41) | Signed ℓp residuals, exact boosted guarantee and ≤ 7tT steps for a random-access head emitting indices, with initially clear address marks |
| [Corollary 19 · p. 21](https://arxiv.org/pdf/1406.1579#page=21) | direct | [corollary19](Papers/ApproxModels/Threshold.lean#L49), [strict_gain](Papers/ApproxModels/Threshold.lean#L16) | Exact boost count and strict contraction under the stated small RIP condition with positive-noise budget |
| [Theorem 23 · p. 23](https://arxiv.org/pdf/1406.1579#page=23) | corrected | [theorem23](Papers/ApproxModels/Counting.lean#L128), [count_bound](Papers/ApproxModels/Counting.lean#L65), [zero_log_failure](Papers/ApproxModels/Counting.lean#L136) | Two constant rows contradict the raw log at B = k. Keep the additive linear and first-column terms for all budgets |
| [Theorem 24 · p. 24](https://arxiv.org/pdf/1406.1579#page=24) | corrected | [theorem24](Papers/ApproxModels/Completion.lean#L84), [unstack](Papers/ApproxModels/Unstack.lean#L209), [overflow](Papers/ApproxModels/Completion.lean#L102) | Proved with summed column sparsity ≤ h. Without capacity even a one-site union can fail |
| [Theorem 26 · p. 26](https://arxiv.org/pdf/1406.1579#page=26) | direct | [theorem26](Papers/ApproxModels/Greedy.lean#L122), [half_mass](Papers/ApproxModels/Greedy.lean#L85), [greedy_member](Papers/ApproxModels/Greedy.lean#L40) | Algorithm 5 for p ≥ 1 with harmonic budget. Half the optimal mass suffices, with overlapping selected paths allowed |
| [Theorem 27 · p. 27](https://arxiv.org/pdf/1406.1579#page=27) | corrected | [theorem27](Papers/ApproxModels/Budgets.lean#L30), [build_table](Papers/ApproxModels/Program.lean#L118), [zero_budget](Papers/ApproxModels/Budgets.lean#L43) | Table construction and O(sn(B+1)h) unit-cost bound. Budget zero still takes work |
| [Fact 28 · p. 28](https://arxiv.org/pdf/1406.1579#page=28) | open | — | — |
| [Lemma 31 · p. 29](https://arxiv.org/pdf/1406.1579#page=29) | direct | [lemma31](Papers/ApproxModels/Transport.lean#L84), [sorted_min](Papers/ApproxModels/Transport.lean#L55) | Node and edge cost identity with sorted matching proved optimal by threshold crossings |
| [Lemma 32 · p. 29](https://arxiv.org/pdf/1406.1579#page=29) | corrected | [uncross](Papers/ApproxModels/Transport.lean#L95), [crossing](Papers/ApproxModels/Certificates.lean#L10), [budget_failure](Papers/ApproxModels/Certificates.lean#L26) | Replace a crossing optimum by a sorted optimum. Compare against all supports before imposing a budget |
| [Lemma 33 · p. 30](https://arxiv.org/pdf/1406.1579#page=30) | direct | [lemma33](Papers/ApproxModels/Prices.lean#L87) | Exact feasible recovery at the first price for any minimizing flow in the layered representation |
| [Theorem 34 · p. 31](https://arxiv.org/pdf/1406.1579#page=31) | direct | [theorem34](Papers/ApproxModels/Tail.lean#L88), [initial](Papers/ApproxModels/Prices.lean#L105) | Algorithm 6 and both outcomes including endpoint ties and zero budget |
| [Corollary 35 · p. 32](https://arxiv.org/pdf/1406.1579#page=32) | direct | [tail_oracle](Papers/ApproxModels/Certificates.lean#L93), [residual_eq](Papers/ApproxModels/Certificates.lean#L59) | Real p-th root guarantee for signed grids with budget inflation as stated |
| [Theorem 36 · p. 32](https://arxiv.org/pdf/1406.1579#page=32) | partial | [theorem36_calls](Papers/ApproxModels/Budgets.lean#L72), [log_ratio](Papers/ApproxModels/Budgets.lean#L47) | Equation (33) and all queries including the exact check. Efficient flow implementation remains |
| [Theorem 37 · p. 33](https://arxiv.org/pdf/1406.1579#page=33) | partial | [theorem37](Papers/ApproxModels/Sampling.lean#L126), [row_bound](Papers/ApproxModels/Rate.lean#L51), [head_ok](Papers/ApproxModels/Oracles.lean#L16), [tail_exists](Papers/ApproxModels/Oracles.lean#L41) | Uniform Gaussian AM-IHT recovery with 2s ≤ h, corrected harmonic and logarithmic terms, all iterates and positive-noise stopping. Total time and finite noiseless termination remain |
