# Agnostic Active Learning of Single Index Models with Linear Sample Complexity

[Paper](https://arxiv.org/pdf/2405.09312) · [Statement map](../../Coverage.md) · [Declaration index](../../Inventory.md) · [Build instructions](../../README.md) · [Kernel audit](../../verification.txt)

## What is proved

[Guarantees.lean](Guarantees.lean) gives two regression guarantees with failure probability at most $1/100$. The first fixes the link. The second permits a sample-dependent choice from **all** $L$-Lipschitz functions vanishing at zero, together with all weights. Both the comparator and the output may be arbitrary subject to the displayed empirical objective comparison. In particular, an exact minimizer satisfies the comparison against any fixed comparator. Existence and computation of a minimizer are separate issues.

Take a real finite-dimensional inner product space of dimension $d$, nonzero rows $x_i$ with $\sum_i\langle x_i,w\rangle^2=\|w\|^2$ for all $w$, and a label vector $y$. Let $n$ be the number of rows. For $L,\varepsilon>0$ and $m>0$, sample $m$ times independently with replacement from $p_i=\|x_i\|^2/d$. The formalized sketch loss is the average of squared residuals divided by their sampling probabilities. The penalty is $(\varepsilon/6)\|w\|^2$.

Under the appropriate sample inequality below, if the returned pair beats the comparator $(g,u)$ on the regularized sketch objective for each sample, Lean proves

$$
\Pr\!\left[
  \|\widehat f(X\widehat w)-y\|_2^2 >
  10002\|g(Xu)-y\|_2^2+\varepsilon\|u\|^2
\right]\le \frac{1}{100}.
$$

In the fixed case both links equal $g$. The formal statements use sums against the product probabilities. [Regression.lean](Regression.lean) proves the comparison for a deterministic localization radius, including the zero-radius case. [LeverageLaw.lean](LeverageLaw.lean) proves the normalization of the row law, the bound $\|x_i\|\le1$, and the exact normalized row length $\sqrt d$. The proof starts after removal of zero rows and orthonormalization. A reduction from general matrices, including the effect of zero rows on the objective, remains outside these theorems.

## Sample conditions

Write $b=\sqrt d$ and define

$$
K=1312\left(56b+32b\sqrt{2\log(2m)}\log(d+1)\right),
\qquad U=\sqrt m+2K.
$$

* [fixed_guarantee](Guarantees.lean) requires $2KL^2 U\le (9/1000)m(\varepsilon/6)$.
* [joint_guarantee](Guarantees.lean) allows any $r,\eta>0$ for which $2L^2 B(m,r,\eta)\le (9/1000)m(\varepsilon/6)$. With $C=\log(1+1/r)$, [Rows.budget](JointEmbedding.lean) is

$$
\begin{aligned}
B(m,r,\eta)={}&\left[2624\cdot4\cdot16Cb\cdot16\sqrt{10}+2K\right]U\\
&+2624\cdot16 b^2\sqrt{160C/\eta}\sqrt{mn(r/b)^2}\\
&+8\eta\sqrt{m(2b^2+2nr^2)}\,U.
\end{aligned}
$$

These sufficient conditions retain $\log(2m)$, and the joint result retains the cutoff and discretization parameters. The constants are large. The proofs leave the exact sample complexities in Theorems 2 and 3 open. The uniform embeddings [fixed_embedding](Embedding.lean) and [joint_embedding](JointEmbedding.lean) allow a variable failure budget $\delta$. They use a first moment and Markov's inequality, so they do not give the printed logarithmic dependence on confidence. The [moment conversion](Moments.lean) is proved separately. It does not supply the missing high moments.

## The proof from entropy to risk

1. [Entropy](Entropy.lean) defines the least number of internal centers for a totally bounded pseudometric. The integrand is $\sqrt{\log N(T,d,t)}$ for $t>0$ and zero elsewhere. The identity with integration on $(0,\infty)$ is proved. Every use of the integral in an upper bound includes an integrability proof or an explicit integrability hypothesis. [Products](Products.lean) proves the sum and product bounds. [Restrictions](Restrictions.lean) recenters an external cover on occupied cells.
2. [Chaining](Chaining.lean) uses minimal nets on dyadic scales and subgaussian increment tails. [Dudley](Dudley.lean) proves measurability and integrability of the absolute supremum and bounds its expectation by the infimum of coordinate absolute means plus $328J$. Here $J$ denotes the entropy integral. [Bernoulli](Bernoulli.lean) derives the needed conditions for linear sign processes, including continuous paths and boundedness. [Finite](Finite.lean) proves finite versions including the singleton case.
3. [GaussianShift](GaussianShift.lean) and [Sudakov](Sudakov.lean) derive the dual Sudakov bound by translating a Gaussian density. Gaussian expectation is defined by a density integral divided by the integral of the density. [GaussianMax](GaussianMax.lean) bounds the expected maximum over finitely many rows. [PolarCover](PolarCover.lean) and [PolarIntegral](PolarIntegral.lean) combine this with the [volume estimate](Volumetric.lean) at small radii. The split point is $2b/(d+1)$. No result named Dudley or Sudakov is assumed.
4. [ProcessMetric](ProcessMetric.lean) handles the normalized squared differences, including distinct links. [Decomposition](Decomposition.lean) splits the approximation and increment errors. [NetChaining](NetChaining.lean) and [Joint](Joint.lean) give conditional chaining with abstract covers. [Conditional](Conditional.lean) evaluates the entropy costs for the sampled design.
5. [Symmetry](Symmetry.lean) proves symmetrization for positive integer moments by swapping a sample and an independent copy. [SignCube](SignCube.lean) constructs the product law on Boolean vectors and proves that it yields independent fair signs. [SampledRows](SampledRows.lean) identifies the sign processes and the normalized row losses.
6. To control the sampled matrix $A$ with rows $x_{j_i}/\sqrt{p_{j_i}}$, apply the fixed-link estimate to the identity link on the unit ball. [Rows.rms_bound](Embedding.lean) proves that $z=(\mathbb E\|A\|^2)^{1/2}$ satisfies $z^2\le m+2Kz$ and hence $z\le U$. This proof uses no matrix Chernoff assumption. [Averages](Averages.lean) controls the small-row count and the joint contribution of the error envelope and $\|A\|$ by Cauchy–Schwarz. [JointEmbedding](JointEmbedding.lean) combines these estimates before the ERM comparison.

## Two treatments of the link class

[LinkEntropy](LinkEntropy.lean) builds binary walks on the two half intervals and proves $\log N(\mathrm{Lip}_1,\varepsilon)\le 10/\varepsilon$ and $J\le 2\sqrt{10}$ for the sup distance on $[-1,1]$.

The estimator proof uses a different construction from Appendix C.3. [LogLinks](LogLinks.lean) uses $a=rR$, $z=a(e^{C|t|}-1)$, and the two functions $f(\pm z)/(2LC(a+z))$. Both are normalized 1-Lipschitz links. [LinkCover](LinkCover.lean) pulls their covers back to genuine members of the original link class, with log cardinality at most $160C/\eta$. [ClassBound](ClassBound.lean) bounds the entropy of the representatives, including the contribution of rows below the cutoff.

The paper's interpolation results are proved separately. [Grid](Grid.lean) proves the normalized error estimate for increasing grids. [Interpolation](Interpolation.lean) constructs a clamped piecewise-linear extension, proves the slope bound and the exact scale $2(N+K)$. [CodedMetric](CodedMetric.lean) constructs the pseudometric on the finite code family and proves Corollary 27, including the ceiling estimates. These results do not certify the entire printed net construction in Lemma 24.

## Four corrections to the statements

| Source | What changes and why |
| --- | --- |
| Lemma 12 | The proved expectation bound uses bounded continuous sample paths and measurable integrable coordinates. [Spike](Spike.lean) proves that the unrestricted statement fails for the ordinary metric on $[0,1]$. For uniform $\omega$ take $X_t(\omega)=a\mathbf{1}_{\{\omega=t\}}$. Each coordinate is zero almost surely and each increment has the zero law. The sample supremum equals $a$ almost surely, and the entropy integral is finite independently of $a$. |
| Lemma 13 | The tail controls $\sup_t\lvert X_t-X_{t_0}\rvert$. [Offset](Offset.lean) refutes the absolute tail with only an expected anchor. On a singleton, a centered random offset has zero diameter and entropy, but can exceed any fixed multiple of its absolute mean. The regression applications have a deterministic zero anchor, obtained by taking the two predictions equal. |
| Corollary 14 | The finite-set bound is in expectation. The Euclidean-radius specialization uses the linear sign process, which vanishes at the added origin. |
| Lemma 25 | The displayed discrete distance on page 35 reverses the values. The proofs use zero on equal codes and one otherwise, consistently with Lemma 22. |

The earlier [finite-class and oracle arguments](Main.lean) remain available. See the [statement map](../../Coverage.md) for every partial result and its limitations.

## Verification

Run the following inside the independent `SingleIndex` folder.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The aggregate [Papers.lean](../../Papers.lean) imports all local proof modules, directly or transitively. [Audit.lean](../../scripts/Audit.lean) checks the transitive axioms of every safe local declaration, including generated helpers. Lean's three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit checks proofs of the Lean statements. Source equivalence is a separate mathematical judgment.

The SHA-256 digest of the consulted PDF is `a9f8d034613e7e7ddab7f89c868a77f58c0b563ec4ae54ec56a9169c80c42c20`.
