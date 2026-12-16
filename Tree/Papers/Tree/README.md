# Nearly Linear-Time Model-Based Compressive Sensing

[Original paper](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf) · [Statement map](../../Coverage.md#tree) · [Inventory](../../Inventory.md#tree)

The consulted PDF has SHA-256 `460f12ae3c42e49cff1b8adf4bdf026e2b5accb30659b0af1554614d63479e8d`. Page numbers refer to the PDF. Run `python3 scripts/check_paper.py` in the Tree project.

## HeadApprox, pp. 7–8 and 13

[Partition](Partition.lean) represents a vertex by the list of child indices on its path from the root. A connected subtree contains a local root and every intermediate prefix down to each of its vertices. This allows any finite tree of degree at most d. For Lemma 1, choose a deepest vertex with at least α descendants including itself. Each of its child branches has fewer than α vertices. Cutting there removes between α and 1+d(α−1) vertices and leaves the parent side connected. The inductive partition certificate allows at most ⌈k/α⌉ disjoint pieces. This argument makes the shrinking operation explicit where FindTree says to take a largest subtree.

[Padding](Padding.lean) extends any connected candidate one vertex at a time, first upward and then by shallowest missing vertices. This proves the step needed in Theorem 1 when a comparison piece has size **less** than the exact width in line 5. The same construction turns a rooted size bound into containment in a rooted support of the specified size.

[Greedy](Greedy.lean) proves existence of an exact maximizer and analyzes every possible tie choice. Only chosen subtrees have their weights cleared. Ancestors enter the output but retain their weights for future choices. For nonnegative weights, compare a partition with the first chosen set A. The mass already covered is at most the mass of A, and the residual mass of the first partition piece is also at most that much by optimality. Recurse on the other pieces. The identity for the mass of a union counts overlaps only once. This gives **half the optimal mass**, which implies the requested quarter-mass guarantee for weights |xᵥ|ᵖ and every real p ≥ 1.

[Guarantees](Guarantees.lean) takes a height bound h in edges. Each selected subtree adds at most h strict ancestors. The output budget is ⌈k/α⌉(dα+h). Taking α = h ≥ 1 and k ≥ h gives (2d+2)k as in Corollary 1, with h chosen as ⌈log_d n⌉ for the paper's perfect trees. The Lean theorem is parameterized by the actual height bound.

**Boundary correction.** On p. 5 the paper defines the model at size j using exact cardinality. For j > n even its downward closure is empty. On the perfect binary tree with three vertices, k = α = 2 meets the section's lower bound on k. The search requests four vertices and the claimed output budget is six. `overflow` checks the arithmetic and impossibility. We use width min(dα,n) and cap the model budget at n. Both caps disappear when the requested sizes fit.

Theorem 4 and Corollary 1 remain partial. The proofs bound arithmetic charges for the initial ETP, extractions and affected updates, with α ≤ k for the simplification of the ceiling. The specialized bound is nd²α + 4k(d+1)(d²+1)α². A verified ETP table, heap and implementation cost model remain outstanding.

## Forced roots, ties and corners, pp. 9–10 and 14–15

[Main](Main.lean) uses first-child and next-sibling forests. The earlier `pick` stores only total weight and cardinality, and can discard the root. [Support](Support.lean) adds a decision mask that identifies the selected vertices. For a mandatory root with weight w and child forest F, the returned weight is w plus the selected weight of F, and the returned count is one plus its count. Taking a descendant requires strictly positive surplus. Lemma 4 proves that every maximizing eligible competitor agrees with the mask, weight and count. The same optimum dominates even unrestricted feasible competitors. Lemmas 5 and 7 follow by identifying the forced score with the unclipped value and using continuity at a price tie.

**Lemma 3 has a false discontinuity claim.** A leaf of weight w has clipped value max(0,w−λ), with a corner at w. Its forced weight and size are the constants w and 1. [Corners](Corners.lean) proves the exact recursion for the clipped value's corners, characterized by the absence of an affine neighborhood. The forced root instead inherits the visible breakpoints of its children, without clipping at the root. Its count jumps there, and its gain jumps there at positive prices. This positive-price restriction matters for zero weights. The finite pieces and right-hand constancy follow from `piece`, `locally_fixed` and `right_constant`.

## Pareto sweep and tail recovery, pp. 10 and 15–19

[Sweep](Sweep.lean) builds the candidate set from the forest itself. The proof of `next_price` discharges the earlier descendant-coverage hypothesis in Lemma 6. Active children determine the stored summaries. All maximizing inactive densities equal the next threshold. Activating them together handles ties and preserves the price invariant. [Rows](Rows.lean) proves termination, decreasing prices and exact row contents. It reads the root count before activation. Theorem 2 identifies that count with every eligible optimizer throughout the corresponding half-open interval.

The sweep uses a full recursive specification of the summaries and identifies structurally identical sites. Theorems 2 and 5 retain partial status until the indexed in-place ancestor updates in Algorithm 2 are related to this specification. Theorem 6 bounds the number of batches by the node count and gives an abstract cost estimate. The amortized heap and ancestor-update costs remain unverified.

[Reconstruct](Reconstruct.lean) fuses CalculateB and FindSupport in one postorder traversal, storing each clipped value and decision mask together. For N forest nodes it visits 2N+1 positions including empty pointers. Lemma 8 proves the exact penalized minimum with the mandatory root, weight and row count. The root's contribution cancels in the omitted mass.

**Algorithm 3 misses an endpoint.** Algorithm 2 writes a zero sentinel at n+1, but Algorithm 3 scans from n. [Endpoint](Endpoint.lean) checks a perfect binary tree with root weight 3 and leaf weights 2 and 1. Its distinct thresholds are 3, 2 and 1. The last genuine row has price 1 and count 2. For k = 3, c = 2 and p = 1 this fits the budget but leaves omitted mass 1, while selecting all three vertices gives zero error. The zero-price row achieves zero. This issue is independent of how oversized model budgets are interpreted.

The corrected scan includes the actual zero-price count and takes the least nonnegative feasible price. [Tail](Tail.lean) proves that such a row exists. Every lower nonnegative price exceeds the budget, implying λ(c−1)k ≤ E* where E* is the competitor's omitted p-energy. Penalized optimality gives the factor (1+1/(c−1))^(1/p). `table_tail` proves the same guarantee for the generated table. Theorem 7 remains partial because the optimized runtime is unresolved. The recovery and fast random embedding results in Theorems 3 and 8 remain open.
