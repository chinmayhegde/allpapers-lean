# Fast Recovery from a Union of Subspaces

[Original paper (2016)](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#subspaces) · [Declaration index](../../Inventory.md#subspaces)

## Head boosting and AS-IHT accuracy

The AS-IHT trajectory uses the proxy estimates from [ApproxModels](../ApproxModels/Main.lean). The theorem `accuracy` derives a logarithmic iteration budget and the explicit noise floor. The restricted Gram estimate in [Restricted](../Restricted.lean) acts on vectors of the subspace. An ambient identity operator would also act on the orthogonal complement.

## Theorems 16 and 10

Orthogonal projection onto the enlarged sum gains at least the residual projection energy. Two calls improve a norm ratio a to a squared guarantee a²+a²(1−a)². A separate sequential construction attains a norm ratio 1−ε with n calls when n(cε)² ≥ 1.

## Scope and limitations

The RIP, head capture, tail comparison and projection equations are hypotheses. The model-specific algorithms for histograms, tree structures and low rank approximation are open. The Gaussian family estimate covers a narrower class than general sub-Gaussian measurements.

Build from the repository root with `lake build Papers.Subspaces.Main`.

The SHA-256 digest of the consulted PDF is `e6f0ac63e6ec83952328aff994ac4857ad0faab975868dd077026b1308c1366d`.
