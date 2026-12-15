# Alternating reactivations in PCSF-FAST

**Finding.** With the symmetric initial split and the inactive-endpoint update in Appendix D.2.1, Algorithm 6 can require more than $O(α|E| log |V|)$ edge-part operations. The issue is the event count in Corollary 27. It is independent of the heap implementation.

The references are [Hegde, Indyk and Schmidt, ICML 2015, paper and supplement](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf), Appendix D, and [the coauthor version](https://people.csail.mit.edu/ludwigs/papers/icml15_graphsparsity.pdf), pp. 27–30. The analysis here concerns the specified update rule. It makes no claim about which heuristics are in a separate software release or whether some other algorithm attains the bound.

## The issue in one edge

Call the remaining allowances of the two parts of a crossing edge $a,b$. Their sum is the true residual cost $r$. When the active endpoint exhausts its allowance and the other endpoint is inactive, the rule puts **all** $r$ on the active endpoint and zero on the inactive one. Suppose the active cluster deactivates two time units later. The edge is then asleep at both ends. When the opposite endpoint wakes, its allowance is already zero, causing another event. The endpoint that was previously active is now asleep. In active-first order this yields

$$
(0,r) → (r,0) → (r-2,0) → (0,r-2).
$$

This can repeat with no intervening halving. The paper discusses a reactivation in which the other endpoint stays active. That condition need not hold.

## A connected simple graph

Take $n≥2$, $g=1$, and $H=8n+8$. The graph has $n$ left and $n$ right hubs. Join every left hub to every right hub at cost $2H$. Left hubs have prize 2 and right hubs have prize $H+2$.

For each phase $j=0,…,n-1$ set

$$
T_j=H+4+4j,\qquad B_j=2+2\lfloor j/2\rfloor+(j\bmod 2)H.
$$

On even phases use the left hubs and on odd phases use the right hubs. Give **each** of the $n$ hubs on the chosen side its own new pendant leaf of prize $T_j+2$, joined to that hub at cost $T_j+B_j$. Finally add one anchor of prize $4H$, joined to the first left hub at cost $10H$. The anchor keeps growth running through the last phase. Its edge stays slack throughout. All costs and prizes are positive even integers of magnitude at most $10H$.

## Verification of the schedule

1. All leaves start active. Left hubs run until time 2, right hubs until $H+2$. At $H$, the right allowance of each cross edge reaches zero. The left has grown by 2. The remaining slack is $H-2$, which goes entirely to the right. The right grows for two more ticks, then stops.
2. Inductively, just before $T_j$, each hub on the chosen side has accumulated $B_j$ units. The initial levels are 2 and $H+2$. Each previous activation of that same side added exactly 2. The phase-$j$ leaf has grown by $T_j$. Their edge is tight. At every earlier time $t<T_j$ the leaf has grown by $t$ and the hub by at most $B_j$, so that edge could not have merged early. Equivalently, a first deviation from this schedule cannot come from a future leaf. Its hub's scheduled growth is nondecreasing up to its scheduled merge.
3. Merging a leaf with a dormant cluster gives the union exactly two units of active lifetime. The union expires at $T_j+2$, two units before the next activation. Other hubs on the same side have no edges to it. At these merges the opposite side is dormant. The anchor and the still-active leaf or newly formed cluster ensure at least two active clusters. The stopping condition cannot prevent any of these events.
4. At $T_j$, accumulated endpoint growth on every cross edge is $B_j+B_{j+1}$. Thus $r_j=2H-B_j-B_{j+1}=H-4-2j>4$. No cross edge can merge throughout these phases. Each newly active endpoint has allowance zero, so **all** $n^2$ cross edges get processed immediately. The residual goes entirely to the active side. Before expiry they consume two units and the same situation recurs with the sides exchanged. This argument is unaffected by the ordering of the simultaneous leaf merges. It also verifies that the presumed growth schedule is self-consistent.

There are $|V|=n^2+2n+1$ vertices and $|E|=2n^2+1$ edges. Cross edges alone require $n^2(n+1)$ stale events, including the first burst at $H$. Here $α=O(log n)$. Consequently the count is $Ω(n^3)$ versus the claimed $O(n^2 log^2 n)$ time bound. A single shared priority queue entry representing a batch of many edges would be a different implementation requiring a different analysis.

## Scope of the machine checks

[Alternating.lean](Alternating.lean) checks the single-edge accounting, burst sizes and growth comparison. [Bursts.lean](Bursts.lean) carries the two residual allowances of every unmerged leaf cohort and the anchor. In a time interval with fixed activity, a free leaf meeting its threshold receives the entire residual when the hub sleeps. If both endpoints grow, they share it. The lemma `flow_fits` proves that each pair remains nonnegative and sums to the actual slack. At a tight edge the two entries must both be zero.

[Reactivation.lean](Reactivation.lean) proves the schedule by induction in a model specialized to this family. It represents the identical copies within each leaf cohort by a single pair of allowances. Its `Trace` relation records the hub levels, surviving leaves, anchor, cross allowances and event count at each joint deactivation. The proof of `joint_run` checks the inequalities for **every** remaining cohort, carries one ledger from initialization to the last merge and verifies the exact charge at each reactivation. Theorem `full_trace` reaches the final state with only the anchor active. Theorem `trace_lower_bound` supplies a trace exceeding any constant multiple of the proposed bound.

The formal trace processes simultaneous identical events in batches and counts the individual cross edges in each batch. Equivalence to a general priority queue under arbitrary tie breaking is outside this proof. The independent executable replay below tests two orderings.

[events.py](events.py) constructs the actual graph, scans to the next event, keeps cluster budgets and per-vertex growth, and processes merges, deactivations and edge-part resets with integer arithmetic in half-units. It checks every predicted cross-edge burst, in forward and reverse edge order. It skips internal edges and stops before pruning. The number of stale events on other edges can depend on tie order. The runtime of this scan-based test is irrelevant to the event count. Reproduce [replay.txt](replay.txt) with

~~~sh
python3 Papers/Graph/events.py 2 4 8 16 32 64
~~~

| n | Vertices | Edges | Published rule, stale cross events | Rounded rule, stale cross events |
|---:|---:|---:|---:|---:|
| 2 | 9 | 9 | 12 | 4 |
| 4 | 25 | 33 | 80 | 16 |
| 8 | 81 | 129 | 576 | 64 |
| 16 | 289 | 513 | 4,352 | 256 |
| 32 | 1,089 | 2,049 | 33,792 | 1,024 |
| 64 | 4,225 | 8,193 | 266,240 | 4,096 |

## A possible repair

On the doubled integer grid use separate notification thresholds. After each reset of a crossing edge with positive slack $r$, give **both** endpoints an alarm after $⌈r/2⌉$ further active ticks. Track the actual constraint separately. For odd $r$ the sum of the thresholds is $r+1$. Retain due alarms even when an endpoint deactivates at the same instant. Process expirations first. If a tight edge has two dormant ends, mark both alarms due on reactivation. Dismiss internal edges. Set both thresholds anew for each stale event.

Before either alarm, total growth is less than $r$. If both endpoints are active, the residual is even by the clock parity invariant, so the moats cannot cross between ticks. A fired alarm consumes at least half of the previous residual. The positive residual after $j$ fires is at most $r/2^j$. This avoids a long chain of zero-allowance wake-ups.

[Grid](Growth/Grid.lean), [Timed](Growth/Timed.lean) and [Complexity](Growth/Complexity.lean) give the repair a formal growth semantics. In the proof, simultaneous alarms are drained before changing cluster activity. A zero-slack cache has alarms at both ends. A legal structural run has a timed realization with the same output and bounded event count. The converse direction erases alarms from a timed run. [Total](Growth/Total.lean) derives a conditional time bound for the corrected decoder. [The executable](Growth/Fast.lean) has separate primitive proofs and [test results](solver-tests.txt). Proving the entire executable refines the timed specification is still open.

The tested Lean solver recorded 33,024 stale notifications across **all** edges at $n=64$. The 4,096 in the table counts only cross edges in the independent scan replay. The proof of the repaired bound does not apply to the original zero-allowance rule.
