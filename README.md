# Independent Lean projects

Each of the 21 paper folders builds independently against the pinned Lean 4.19.0 and Mathlib versions. Run `lake exe cache get` and `python3 scripts/check_paper.py` inside any paper folder. No sibling project is required.

## Source coverage

74 direct · 120 partial · 45 corrected · 3 refuted · 27 open

These are counts of surveyed source statements. A partial result can still have a completely checked Lean proof. Its hypotheses, conclusion or rate differ from the published result. Corrected entries prove a revised claim, and refuted entries record counterexamples. No paper is certified complete as printed.

The [Depth update](Depth/Papers/Depth/README.md) proves scalar stopping times and corrects two recurrence errors. The [Attention review](Attention/Papers/Attention/README.md) checks the sliding-window coverage failure and a replacement reduction.

The [ApproxModels update](ApproxModels/Papers/ApproxModels/README.md) proves the CEMD head guarantee, checks the boosting runtime, corrects support counting and addition, and derives uniform Gaussian recovery with explicit sample bounds. The [GAN review](GAN/Papers/GAN/README.md) explains why zero slack alone cannot repair Theorem 2.2.

The [Subspaces update](Subspaces/Papers/Subspaces/README.md) proves recursive head boosting and AS-IHT error bounds, checks counterexamples to the printed guarantees and repairs the histogram head and tail searches. It gives a sharp pruning guarantee, a five-piece pixel construction and dense Gaussian RIP for rectangle spans.

The [MatrixQueries update](MatrixQueries/Papers/MatrixQueries/README.md) proves adaptive filtering and Gaussian initialization, corrects the binary search and verifies the resulting (3+ε) approximation guarantee.

The [LowRank update](LowRank/Papers/LowRank/README.md) proves the log-determinant Hessian and Gaussian covariance bounds, corrects the PSD convergence argument and verifies a signed spectral variant of MAPLE.

The [Tree update](Tree/Papers/Tree/README.md) covers the head and tail approximation guarantees, corrects the Pareto discontinuity rule and checks a counterexample to the printed scan.

The [StructuredPhase update](StructuredPhase/Papers/StructuredPhase/README.md) proves Gaussian descent with explicit local conditions and reduces spectral initialization to moment bounds.

The [Incoherent update](Incoherent/Papers/Incoherent/README.md) proves sparse SPIN recovery, corrects noisy bounds and gives a conditional random measurement result. See [progress](PROGRESS.md) for the remaining gaps.

The [SingleIndex update](SingleIndex/Papers/SingleIndex/README.md) extends the independent export at `af0c9f8`. The [statement map](SingleIndex/Coverage.md) now links all 26 surveyed labels to proofs, including two counterexamples for unrestricted process bounds. The [estimator guarantees](SingleIndex/Papers/SingleIndex/Guarantees.lean) apply to an orthonormal-column design with nonzero rows and explicit sample conditions.

## Build and dependency checks

The paper audit checks every safe project declaration, including generated helpers. The only permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The table counts copies of shared proofs in different projects.

Run `python3 scripts/check_index.py` at the repository root to compare sources, pinned configuration, stored audit logs, and coverage counts against this index. Add `--build` to rerun all 21 paper checks using their individual environments. Only the latter command invokes Lean. The [index checker](scripts/check_index.py) also defines the SHA-256 fingerprint used below.

| Paper | Modules | Audited declarations | Build | SHA-256 prefix |
| --- | ---: | ---: | --- | --- |
| [Model-Based Compressive Sensing](ModelCS/README.md) | 38 | 1,181 | Pass | `ad1a1b641fca9e98` |
| [Signal Recovery on Incoherent Manifolds](Incoherent/README.md) | 10 | 173 | Pass | `d2d6dfbdc33cbb07` |
| [Nearly Linear-Time Model-Based Compressive Sensing](Tree/README.md) | 14 | 403 | Pass | `af945d34918baf25` |
| [NuMax: A Convex Approach for Learning Near-Isometric Linear Embeddings](NuMax/README.md) | 40 | 1,208 | Pass | `1f67b0b0583c366a` |
| [Approximation Algorithms for Model-Based Compressive Sensing](ApproxModels/README.md) | 52 | 1,616 | Pass | `8b14b258ef5d3c2c` |
| [A Nearly-Linear Time Framework for Graph-Structured Sparsity](Graph/README.md) | 52 | 1,949 | Pass | `9fc0c21e62a8017d` |
| [Fast Recovery from a Union of Subspaces](Subspaces/README.md) | 56 | 1,713 | Pass | `45790625c1772c97` |
| [Collaborative Deep Learning in Fixed Topology Networks](Consensus/README.md) | 12 | 192 | Pass | `690afa798397de25` |
| [Fast, Sample-Efficient Algorithms for Structured Phase Retrieval](StructuredPhase/README.md) | 48 | 1,340 | Pass | `ba2329c6ef5a8243` |
| [Fast Low-Rank Matrix Estimation without the Condition Number](LowRank/README.md) | 34 | 318 | Pass | `9c86e11d0317142f` |
| [Solving Linear Inverse Problems Using GAN Priors: An Algorithm with Provable Guarantees](GAN/README.md) | 43 | 1,211 | Pass | `5307a79472d2af6f` |
| [Phase Retrieval for Signals in Unions of Subspaces](UnionPhase/README.md) | 39 | 1,218 | Pass | `5c38c5875f35b2be` |
| [Algorithmic Guarantees for Inverse Imaging with Untrained Network Priors](Untrained/README.md) | 48 | 1,304 | Pass | `05bd1cf74be61862` |
| [A Kaczmarz Algorithm for Solving Tree Based Distributed Systems of Equations](Kaczmarz/README.md) | 17 | 395 | Pass | `7ca51e5a9d2333f9` |
| [Provably Convergent Algorithms for Solving Inverse Problems Using Generative Models](Generative/README.md) | 44 | 1,272 | Pass | `dbbec38778aef024` |
| [Implicit Sparse Regularization: The Impact of Depth and Early Stopping](Depth/README.md) | 11 | 66 | Pass | `6de5b003c4a98e1f` |
| [Active Learning for Single Neuron Models with Lipschitz Non-Linearities](Neuron/README.md) | 38 | 1,201 | Pass | `13881ece5f45c4fe` |
| [On The Computational Complexity of Self-Attention](Attention/README.md) | 6 | 144 | Pass | `bf990e89fd3c0d7d` |
| [On The Fine-Grained Hardness of Inverting Generative Models](Inversion/README.md) | 3 | 49 | Pass | `75d76b9ce3699b9c` |
| [Agnostic Active Learning of Single Index Models with Linear Sample Complexity](SingleIndex/README.md) | 76 | 1,941 | Pass | `4ef8d7a0061094a2` |
| [Query Efficient Structured Matrix Learning](MatrixQueries/README.md) | 62 | 1,510 | Pass | `ebcdbd4fd923b90e` |
