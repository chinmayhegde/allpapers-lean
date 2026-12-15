# A Kaczmarz Algorithm for Solving Tree Based Distributed Systems of Equations

[Original paper (2021)](https://arxiv.org/pdf/1904.05732) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#kaczmarz) · [Declaration index](../../Inventory.md#kaczmarz)

## Theorem 18 and equation (43)

**The stated spectral-radius bound fails.** [Instability.lean](Instability.lean) gives a path of 20 nodes with relaxation one and zero right-hand sides. The normals in order are $(0,1)$, $(1,-1)$ and then 18 copies of $(1,0)$. The solution is uniquely zero. Each clean row is the usual Kaczmarz update. The full sweep is $B(x,y)=(0,x/2)$, so $B^2=0$ and the spectral radius vanishes.

Starting at zero, nodes 3 through 19 each introduce dispersion error $(0,1)$ and pooling error alternating by pass between $(1,0)$ and $(0,1)$. All other errors vanish. Every node error has norm at most one. The first pass yields $(17,17)$. The next pass yields $(0,85/2)$ because $17/2$ survives the clean sweep, 17 comes from dispersion and 17 from pooling. These two states repeat. Lean verifies the update formula, uniqueness, node count, errors, entire trajectory, spectral radius and limsup. The limsup is $42.5$, greater than $2×20/(1-0)=40$. Counting depth in edges would lower the proposed bound further.

The step from an operator norm to the spectral radius loses control of how a change of norm rescales the errors. [Network.lean](Network.lean) proves `corrected18` with a Euclidean contraction factor $q<1$ obtained by compactness. For at most $d$ nodes per path and each local error bounded by $M$,

$$
\|x_n-u\| ≤ q^n\|x_0-u\|+(1-q^n)\frac{2dM}{1-q}.
$$

It also proves the limsup bound. The consistent-system convergence theorems do not rely on the failed spectral-radius step.

## Tree and Hilbert space results

[Lemma 3](RowFormula.lean) now proves nonexpansion of the actual affine updates on every path and of the whole recursively pooled pass. This holds for arbitrary right-hand sides, including inconsistent systems, and permits zero pooling weights.

- [Tree.lean](Tree.lean) defines a finite branching tree, multiplies conditional edge weights, and proves normalization and the pooling identity. [Propagation.lean](Propagation.lean) unfolds the node errors along each path. Its sum over paths counts each pooling error once with its total descendant weight.
- [Hilbert.lean](Hilbert.lean) proves Lemma 5 for finite dimensions. In an arbitrary Hilbert space it proves the version with the closure of the range. It also proves the energy identity, nonexpansion and the unit-circle eigenvalue condition for real or complex relaxed row products.
- [Pool.lean](Pool.lean) and [Powers.lean](Powers.lean) treat positive weighted products. They prove the common fixed-space description, near-isometry limits, strong convergence to the nullspace projection, and a strict spectral-radius bound on its orthogonal complement.
- [Network.lean](Network.lean) connects the recursive tree pass to the product formula. [Consistent.lean](Consistent.lean) proves convergence to the minimum-norm solution for row-space starts, and linear convergence of the restricted affine recursion. [RowFormula.lean](RowFormula.lean) identifies the translated projections with the actual row formula and the solution predicate with the original scalar equations.
- [Rows.lean](Rows.lean), [Contraction.lean](Contraction.lean), [LeastSquares.lean](LeastSquares.lean) and [Main.lean](Main.lean) give the real normalized-row argument including the weighted least-squares limit as relaxation decreases to zero.

## Scope and limitations

The complex development uses row spaces represented by orthogonal complements of nullspaces. The exact block triangular matrix identity in (33), the full complex weighted least-squares limit and the detailed correspondence to every stacked matrix definition still need review. The real development uses a residual formula for the small-relaxation limit.

Build from the repository root with `lake build Papers.Kaczmarz.Main`.

The SHA-256 digest of the consulted PDF is `292ac1021eb1d0762f084dbce55d1941dd6f7a014d95d0a54b6a7fd11f2224b2`.
