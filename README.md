# Independent Lean projects

Revision `af0c9f8` includes 21 separately checked projects. Every folder contains the local proofs it uses. Fetch the locked Mathlib dependencies with `lake exe cache get` and run `python3 scripts/check_paper.py` in that folder.

The source comparison lists 21 direct matches, 125 partial results, 10 corrections, 3 refutations and 110 unmapped statements. No paper is certified complete as printed. Open the folder for original sources, theorem coverage and limitations.

Each paper has its own source tree, aggregate import, version lock and verification log. The project builds used separate output directories. The dependency cache was shared. The kernel audit checked every safe project declaration, including generated helpers. Only the three canonical axioms were allowed.

Counts in this table include copies of shared proofs. The fingerprint covers the local Lean sources and pinned project configuration. This table certifies build coverage only.

| Paper | Modules | Audited declarations | Build | SHA-256 prefix |
| --- | ---: | ---: | --- | --- |
| [Model-Based Compressive Sensing](ModelCS/README.md) | 38 | 1,181 | Pass | `ad1a1b641fca9e98` |
| [Signal Recovery on Incoherent Manifolds](Incoherent/README.md) | 3 | 24 | Pass | `da9a69f8e46f777d` |
| [Nearly Linear-Time Model-Based Compressive Sensing](Tree/README.md) | 3 | 87 | Pass | `d6c95d2d1bf9fec0` |
| [NuMax: A Convex Approach for Learning Near-Isometric Linear Embeddings](NuMax/README.md) | 40 | 1,208 | Pass | `1f67b0b0583c366a` |
| [Approximation Algorithms for Model-Based Compressive Sensing](ApproxModels/README.md) | 33 | 1,142 | Pass | `3bc6d69abb7e8895` |
| [A Nearly-Linear Time Framework for Graph-Structured Sparsity](Graph/README.md) | 52 | 1,949 | Pass | `9fc0c21e62a8017d` |
| [Fast Recovery from a Union of Subspaces](Subspaces/README.md) | 35 | 1,158 | Pass | `a635fdcfcf7d8414` |
| [Collaborative Deep Learning in Fixed Topology Networks](Consensus/README.md) | 12 | 192 | Pass | `690afa798397de25` |
| [Fast, Sample-Efficient Algorithms for Structured Phase Retrieval](StructuredPhase/README.md) | 40 | 1,220 | Pass | `769a38d95dafd853` |
| [Fast Low-Rank Matrix Estimation without the Condition Number](LowRank/README.md) | 4 | 14 | Pass | `f6d8c12cbdd92dfb` |
| [Solving Linear Inverse Problems Using GAN Priors: An Algorithm with Provable Guarantees](GAN/README.md) | 42 | 1,206 | Pass | `cf0b53ab3b2e75df` |
| [Phase Retrieval for Signals in Unions of Subspaces](UnionPhase/README.md) | 39 | 1,218 | Pass | `5c38c5875f35b2be` |
| [Algorithmic Guarantees for Inverse Imaging with Untrained Network Priors](Untrained/README.md) | 48 | 1,304 | Pass | `05bd1cf74be61862` |
| [A Kaczmarz Algorithm for Solving Tree Based Distributed Systems of Equations](Kaczmarz/README.md) | 17 | 395 | Pass | `7ca51e5a9d2333f9` |
| [Provably Convergent Algorithms for Solving Inverse Problems Using Generative Models](Generative/README.md) | 44 | 1,272 | Pass | `dbbec38778aef024` |
| [Implicit Sparse Regularization: The Impact of Depth and Early Stopping](Depth/README.md) | 4 | 19 | Pass | `01723f6ccac1af01` |
| [Active Learning for Single Neuron Models with Lipschitz Non-Linearities](Neuron/README.md) | 38 | 1,201 | Pass | `13881ece5f45c4fe` |
| [On The Computational Complexity of Self-Attention](Attention/README.md) | 5 | 125 | Pass | `da30729f20c747cc` |
| [On The Fine-Grained Hardness of Inverting Generative Models](Inversion/README.md) | 3 | 49 | Pass | `75d76b9ce3699b9c` |
| [Agnostic Active Learning of Single Index Models with Linear Sample Complexity](SingleIndex/README.md) | 39 | 1,208 | Pass | `05477dd43e0965bb` |
| [Query Efficient Structured Matrix Learning](MatrixQueries/README.md) | 35 | 1,160 | Pass | `71ce7538428c916c` |
