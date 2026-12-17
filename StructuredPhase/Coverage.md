# Statement map

## StructuredPhase

[Fast, Sample-Efficient Algorithms for Structured Phase Retrieval](Papers/StructuredPhase/README.md)

0 direct · 2 partial · 2 corrected · 0 refuted · 0 open

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 3.1 · p. 5](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf#page=5) | partial | [sparse_capture](Papers/StructuredPhase/Selection.lean#L54) · [spectral](Papers/StructuredPhase/Spectral.lean#L76) · [init_probability](Papers/StructuredPhase/Initialize.lean#L73) · [pipeline](Papers/StructuredPhase/Pipeline.lean#L45) | Algorithm 1 with top-s selection, leading direction and Gaussian power control. Entry concentration at the claimed sample count remains. |
| [Theorem 3.2 · p. 6](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf#page=6) | corrected | [sparse_descent](Papers/StructuredPhase/Families.lean#L41) · [trajectory](Papers/StructuredPhase/Descent.lean#L171) · [five_passes](Papers/StructuredPhase/Descent.lean#L97) | Sign-invariant 0.85 contraction at every step with exponential confidence. Explicit local radius, residual and inner length conditions. |
| [Theorem 4.1 · p. 7](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf#page=7) | partial | [block_capture](Papers/StructuredPhase/Selection.lean#L66) · [threshold_failure](Papers/StructuredPhase/Pipeline.lean#L11) · [entries_suffice](Papers/StructuredPhase/Entries.lean#L79) · [pipeline](Papers/StructuredPhase/Pipeline.lean#L45) | Algorithm 3 on uniform blocks. Replaces the false lower bound before (32). Block-rate concentration remains. |
| [Theorem 4.2 · p. 7](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf#page=7) | corrected | [block_descent](Papers/StructuredPhase/Families.lean#L62) · [refitted](Papers/StructuredPhase/Descent.lean#L129) · [exponential](Papers/StructuredPhase/Rates.lean#L54) | Algorithm 4 with exact model CoSaMP and final refit. Local contraction with exponential confidence at order s + (s/b) log(n/s). |
