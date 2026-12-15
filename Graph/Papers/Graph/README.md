# A Nearly-Linear Time Framework for Graph-Structured Sparsity

[Original ICML paper](https://proceedings.mlr.press/v37/hegde15.html) · [PDF with supplement](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf) · [Index](../../README.md)

**Read first.** [The runtime counterexample](RuntimeCounterexample.md) gives a family on which the published inactive-endpoint update violates the event bound. The deterministic hypothesis of Theorem 12 also needs correction. This project separates the printed results, the corrected results, and the remaining implementation obligations.

Run `lake build Papers.Graph.Main` at the repository root. Run `python3 scripts/check_paper.py` to audit the transitive dependencies. The default namespace is `Papers.Graph`. [Main.lean](Main.lean) imports every part and retains the original `bracket` and `middle` calculations.

## Corrected deterministic results

A forest is built by adding fresh roots and adding fresh vertices by edges from existing vertices. We use upper bounds on roots, edges and weight. A forest with exactly $g$ components and $s$ vertices has $k=s-g$ edges. Write $M(g,k,B)$ for the resulting family, and allow the signal to be supported on a subset. [Forest.lean](Forest.lean) proves the vertex bound and closure under unions by skipping duplicate vertices. This avoids assuming that a forest can always be padded.

**Theorem 11.** For $k>0,B>0$, give each edge an additional cost $B/k$, and divide by $2B$. Every input support has a feasible witness. Prune *both* search candidates and the early return to normalized cost at most one. The estimate `corrected11` in [Tour.lean](Tour.lean) returns a support in $M(g,2k,2B)$ whose restricted norm is at least the optimal comparison norm divided by $√14$. The corresponding tail selector returns a support in $M(g,5k,5B)$ with squared loss factor 5.4. This implies the weaker norm factor 3 used downstream. The original proof used a cost bound of $2C$ as if it were $C$. The revised charge uses $s-g$ in place of $s$ so the tail also meets $5s$ vertices. The zero vector selects the empty support. The normalized fast reduction excludes the degenerate $k=0$ and $B=0$ cases.

**Theorem 12.** [Recovery.lean](Recovery.lean) proves `theorem12` with a squared-norm RIP constant of 0.001 on each sum of a signal support, a previous tail support and 100 head supports. This applies to the exact restricted normal equations and also to a single restricted gradient update from the previous iterate. It gives

$$
‖x-a_i‖ ≤ 2^{-i}‖x‖ + 440‖e‖.
$$

For positive noise, [Growth.recovery](Growth/Recovery.lean) gives error at most $441‖e‖$ at $i=⌈\log_2(‖x‖/‖e‖)⌉_+$. The iterate has at most $g$ roots, $5s$ vertices and weight $5B$. The iteration count uses unknown norms. [Growth.noiseless](Growth/Noiseless.lean) proves eventual exact recovery of the actual restricted least-squares decoder. It constructs a solution of the normal equations by projecting to the measurement image and lifting a preimage. This exact conclusion uses a positive minimum missed prize and does not apply to the one-step gradient variant.

**Solver assumptions.** The primary recovery theorems take a finite edge list, nonnegative edge costs, positive budgets and the corrected union RIP. They require no approximation oracle, dual certificate or assumed trajectory. The random versions derive the RIP from the measurement law. The mathematical solver chooses among valid runs and the tree pruner uses finite maximization. Both use noncomputable choices. The executable below implements the PCSF subproblem.

**Exact output size in Theorem 11.** [Path.lean](Path.lean) also proves `exact_size_issue`. A five-vertex unit path has a feasible edge when $s=2$ and $g=B=1$. A connected output on exactly $2s+g=5$ vertices requires four edges, exceeding the weight cap of two. The corrected formulation uses upper budgets.

**Why the printed RIP fails.** On a path, repeat the first column of the identity as a final column. Every proper interval is isometric, while the two distinct endpoint impulses have identical data. [Audit.lean](Audit.lean) proves the window version. [Path.lean](Path.lean) proves it for the same `Spans`, `WGM`, `coord` and `RIP` predicates as the recovery development. Every one-root support on a unit path has diameter bounded by its edge count. The two endpoint impulses have exact-size connected certificates. Even with the noise norm supplied to the decoder, `no_stability` defeats any proposed uniform constant using arbitrarily small positive common noise. Increasing only the size and weight while keeping one component does not cover differences between separated signals. The corrected RIP enlarges the component count as well.

## Proof guide

The [declaration index](../../Inventory.md) links to the full theorem statements. Run `python3 scripts/check_paper.py` to see the aggregate axiom check. The new proof follows contraction and expansion directly. It does not require reconstruction of the historical laminar dual.

| Paper | Main result in Lean | Scope |
|---|---|---|
| Definitions 1–2, Theorem 13 | [Forest](Forest.lean), [Coding](Coding.lean) | Finite support model, union closure and a counting proof via local port labels |
| 3 | [iid_recovery](Growth/IID.lean), [iid_noiseless](Growth/Noiseless.lean) | Explicit product law, fixed tolerance and corrected support unions |
| 5, 21–25 | [correctness](Growth/Algorithm.lean), [solve](Growth/Progress.lean), [theorem5](Growth/Recovery.lean) | Growth, reverse pruning, existence and approximation for finite input graphs |
| 6, 26 | [grid_event](Growth/Grid.lean), [refine_run](Growth/Timed.lean) | Integral jump times under scaled prices and even edge costs |
| 7, 27–28 | [repaired](Growth/Complexity.lean), [repaired28](Growth/Complexity.lean) | Revised alarm rule. Event count and time with stated operation prices |
| 8–9, 14–15 | [Search](Search.lean), [Forest](Forest.lean), [Invoice](Growth/Invoice.lean) | Normalized tail search with $ν=5/2$, fixed approximation parameters |
| 10–11, 16–18 | [Tour](Tour.lean), [Calls](Growth/Calls.lean) | Doubled walks, proportional budgets, corrected head and recorded trials |
| 12 | [Recovery](Recovery.lean), [Growth](Growth/Recovery.lean), [Total](Growth/Total.lean) | Corrected RIP, concrete mathematical iteration, error and operation bound together |

### Prize-collecting Steiner forest

Each [run](Growth/Algorithm.lean) subtracts equal time from active prizes and subtracts the elapsed time times the number of active endpoints from each crossing cost. The next event exhausts a prize or makes an edge tight. Feasibility forbids passing an earlier event. Ties allow either valid event. Every structural event decreases the sum of the active count and representative count. [Progress](Growth/Progress.lean) proves existence with at most $2(d-\min(g,d))$ such events.

On contraction, [comparison forests](Growth/Forest.lean) may acquire loops and repeated vertices. On expansion, the selected output remains acyclic. [Expand](Growth/Expand.lean) puts the tight edge back when both children are needed. [Prune](Growth/Prune.lean) drops a formerly dormant child with no surviving external edge. Every retained dormant vertex then has degree at least two. The [degree sum](Growth/Charge.lean) bounds the output's growth charge and the competing forest's charge in opposite directions. Induction proves

$$
c(F)+2π(V∖V_F) ≤ 2c(F') + 2π(V∖V_{F'})
$$

for every competitor with at most $g$ roots. [Dual](Dual.lean), [Cuts](Cuts.lean) and [Certified](Certified.lean) retain the independent certificate-based proof. The recursive argument bypasses the need to assume those certificates.

### Gaussian measurements

[Gaussian](Growth/Gaussian.lean) integrates the exponential of a scaled Gaussian square, factors the product integral, and proves two Chernoff bounds. [Net](Growth/Net.lean) uses disjoint balls to bound a maximal packing on the unit sphere. [Uniform](Growth/Uniform.lean) proves failure probability at most $2·40000^r\exp(-n/10^8)$ for RIP with squared-norm tolerance 0.001 on a fixed subspace of dimension at most $r$. [IID](Growth/IID.lean) uses characteristic functions and product measures to derive the projection law for independent standard entries divided by $√n$.

For the enlarged model set $G'=202g$, $K'=1206k$ and $r=G'+K'$. For positive integer $q$ satisfying $1206B≤rq$ and at most $ρ$ port labels per vertex and integer weight, put

$$
M=\left(\sum_{i=0}^{G'}\binom{d}{i}\right)(qρ+2)^{4r}.
$$

For positive $n$ and $ε$, the proved sufficient threshold is

$$
n≥10^8\log(2M·40000^r/ε).
$$

The failure set has outer measure at most $ε$. The estimate is uniform over signals and perturbations. The constants are conservative. It gives a finite sufficient threshold, without claiming the sharp constants of equation (5).

### Runtime and executable

For the published rule, [Bursts](Bursts.lean) and [Reactivation](Reactivation.lean) prove the simultaneous schedule of the [alternating family](RuntimeCounterexample.md#verification-of-the-schedule). A common ledger tracks all unmerged leaf cohorts and the anchor. The checked trace counts $n^2(n+1)$ stale cross events from start to termination. This proof uses symmetry within a cohort. It does not certify a particular priority queue or every tie order.

[Playback](Growth/Playback.lean) splits a growth interval at rounded half-slack alarms. [Grid](Growth/Grid.lean) propagates the clock and parity invariants. [Timed](Growth/Timed.lean) drains simultaneous notifications before changing the active set. A tight edge has due alarms on both sides. The timed and untimed specifications preserve the same forest. [Complexity](Growth/Complexity.lean) derives the event trace with at most $2d+(h+2)m$ events for $d$ vertices, $m$ edges and initial costs below $2^h$ ticks. This proof addresses the revised rule described in [the counterexample](RuntimeCounterexample.md).

[Calls](Growth/Calls.lean) records every bisection trial, including tests and final endpoint reevaluations. [Invoice](Growth/Invoice.lean) proves each billed PCSF call admits a timed run producing its actual vertex set, edge count and weight. [Total](Growth/Total.lean) combines 100 residual head calls and one tail per gradient iteration with the recovery theorem. For $L=1+⌊\log_2 d⌋$ and $I$ iterations the budget is

$$
I\big(2T_X+101((13+q)(12+b)+6)mCL^3\big).
$$

Here $q$ is the prize-ratio exponent, independent of the coding parameter. The assumptions are $d≤2m$, ratio of total to minimum positive prize at most $d^q$ on each nonzero request, and a common grid per PCSF invocation with even edge costs below $2^{bL}$ ticks. Each event is charged $CL$ operations, setup and cleanup each $(d+m)CL$, and two additional passes per projection. $T_X$ covers one matrix application and vector operations. Arbitrary real data need not meet the precision assumptions. The estimate excludes the cost of exact least squares.

[Fast.solve](Growth/Fast.lean) handles integral prizes and weights on a doubled grid. It uses weighted union, lazy invalidation, offset leftist heaps and a reverse pass through the merge history. [Heap](Heap.lean), [Queue](Growth/Queue.lean) and [Operations](Growth/Operations.lean) prove primitive specifications including insertion, removal, meld, lookup under the size invariant, merge clocks, key translation, ticket decoding and a conditional loop budget.

[Balance](Growth/Balance.lean) proves conservation of root mass and the doubling invariant for the executable array merge. The theorem `unite_invariant` preserves the accumulated clock of every vertex at the merge time. The history theorem covers arbitrary interleavings of valid merges, unchanged parent and size fields during edits, and queue insertions. It proves that the logarithmic lookup budget suffices along those histories.

**Remaining implementation proof.** Lean has not proved that every execution of the array-based solver maintains those invariants, refines a timed run, returns before its fuel limit, or realizes the prescribed operation prices. The mathematical time theorem concerns the priced event model. The executable tests give additional evidence on finite instances. The noncomputable recovery construction has no compiled implementation of all projection and matrix operations.

Run the following at the repository root after building.

~~~sh
python3 scripts/test_pcsf.py
python3 Papers/Graph/events.py 2 4 8 16 32 64
~~~

[Executable test results](solver-tests.txt) include an empty graph, 6,912 exhaustive three-vertex inputs and 1,500 seeded multigraphs. The test enumerates competing forests, checks feasibility and the prize-collecting inequality, and checks operation counts. Twelve larger cases use the alternating family with both edge orders and check feasibility and counts without exhaustive optimization. [The independent replay](replay.txt) counts cross-edge events separately from all stale events.

For individual instances, run `lake env lean --run scripts/RunPCSF.lean`. Supply one line of space-separated natural numbers per case, beginning with vertex count, edge count, component budget and the vertex prizes, followed by one triple per edge with zero-based endpoints and cost. Output fields separated by vertical bars give reset and extraction counts, selected vertices and selected edge indices.

Consulted PDF SHA-256 `77853fc58ea8eac8acefa7c5fb9541b97098e66cb5efc47bd3ffdf523e8c673c`.
