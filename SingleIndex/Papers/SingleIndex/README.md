# Agnostic Active Learning of Single Index Models with Linear Sample Complexity

[Original paper (2024)](https://arxiv.org/pdf/2405.09312) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#singleindex) · [Declaration index](../../Inventory.md#singleindex)

## Localized ERM and finite joint classes

The result `finite_class` derives a simultaneous guarantee for any finite joint class of links and weights. The same sample is used for selection and comparison. The fixed-link theorem [Neuron.guarantee](../Neuron/Estimation.lean) constructs the regularized estimator and gives a quadratic dimension bound via [Leverage](../Leverage.lean) and [Learner](../Learner.lean).

## Theorems 2 and 3, regularized ERM step

The hypothesis index may encode a weight alone or a link and weight. From the empirical comparator event and the localized embedding, optimality first localizes the selected hypothesis and then yields population loss at most 10002 OPT + 6εr², where r is the comparator prediction norm.

## Scope and limitations

The continuous unknown-link class, entropy and chaining bounds, and near-linear dependence on dimension are open. The finite-class theorem assumes empirical optimality.

Build from the repository root with `lake build Papers.SingleIndex.Main`.

The SHA-256 digest of the consulted PDF is `a9f8d034613e7e7ddab7f89c868a77f58c0b563ec4ae54ec56a9169c80c42c20`.
