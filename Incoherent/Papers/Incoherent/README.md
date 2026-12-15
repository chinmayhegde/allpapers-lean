# Signal Recovery on Incoherent Manifolds

[Original paper (2012)](https://arxiv.org/pdf/1202.1595) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#incoherent) · [Declaration index](../../Inventory.md#incoherent)

## SPIN and incoherent bases

The proof of `lemma4` uses the cross-basis coherence and energy equalities on sparse supports. The theorem `pairs` contracts the sum of the two error norms for exact projection comparisons. The general proof `spin_path` allows noisy data and projection tolerance with an alternative rate.

## Lemma 1 and equation (4)

The inner-product assumption is on the two unnormalized secants. The proof first bounds the norm squared of their sum above and below, then derives uniqueness from the strict lower bound.

## Scope and limitations

The energy hypotheses, geometric secant assumptions and projection comparisons are explicit. The manifold-specific random measurement theorem is open.

Build from the repository root with `lake build Papers.Incoherent.Main`.

The SHA-256 digest of the consulted PDF is `4620ca85f84b09dca970dbec2f31caf8cceec9099d0f85614307f1022f54ea20`.
