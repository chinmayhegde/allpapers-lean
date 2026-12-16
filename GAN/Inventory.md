# GAN

Each module below belongs to this build, including shared results.

## [Papers.ApproxModels.Main](Papers/ApproxModels/Main.lean)

- [`proxy_error`](Papers/ApproxModels/Main.lean#L11)
- [`missed`](Papers/ApproxModels/Main.lean#L25)
- [`iht`](Papers/ApproxModels/Main.lean#L36)
- [`projected_iht`](Papers/ApproxModels/Main.lean#L61)
- [`theorem18`](Papers/ApproxModels/Main.lean#L103)
- [`corollary12`](Papers/ApproxModels/Main.lean#L132)
- [`am_cosamp`](Papers/ApproxModels/Main.lean#L155)

## [Papers.Ball](Papers/Ball.lean)

- [`pack_size`](Papers/Ball.lean#L13)
- [`net`](Papers/Ball.lean#L65)

## [Papers.Core](Papers/Core.lean)

- [`iterate_bound`](Papers/Core.lean#L12)
- [`cancel_sq`](Papers/Core.lean#L21)
- [`triangle`](Papers/Core.lean#L30)
- [`prune`](Papers/Core.lean#L33)
- [`sq_triangle`](Papers/Core.lean#L39)
- [`RIP.cross`](Papers/Core.lean#L49)
- [`RIP.noise`](Papers/Core.lean#L64)

## [Papers.Embedding](Papers/Embedding.lean)

- [`tilt`](Papers/Embedding.lean#L9)
- [`direction`](Papers/Embedding.lean#L19)
- [`chi`](Papers/Embedding.lean#L33)
- [`transfer`](Papers/Embedding.lean#L55)
- [`combine`](Papers/Embedding.lean#L108)
- [`ose`](Papers/Embedding.lean#L126)
- [`family`](Papers/Embedding.lean#L143)
- [`secants`](Papers/Embedding.lean#L156)
- [`threshold`](Papers/Embedding.lean#L180)

## [Papers.GAN.Algorithm](Papers/GAN/Algorithm.lean)

- [`algorithm1`](Papers/GAN/Algorithm.lean#L13)
- [`loss_identity`](Papers/GAN/Algorithm.lean#L30)
- [`projected_loss`](Papers/GAN/Algorithm.lean#L38)
- [`inexact_step`](Papers/GAN/Algorithm.lean#L53)
- [`stepsize`](Papers/GAN/Algorithm.lean#L64)
- [`zero_slack`](Papers/GAN/Algorithm.lean#L74)
- [`nonattainment`](Papers/GAN/Algorithm.lean#L92)

## [Papers.GAN.Curve](Papers/GAN/Curve.lean)

- [`unit_e`](Papers/GAN/Curve.lean#L14)
- [`unit_f`](Papers/GAN/Curve.lean#L15)
- [`perp`](Papers/GAN/Curve.lean#L16)
- [`smooth`](Papers/GAN/Curve.lean#L25)
- [`range_eq`](Papers/GAN/Curve.lean#L29)
- [`closed`](Papers/GAN/Curve.lean#L41)
- [`init`](Papers/GAN/Curve.lean#L45)
- [`hit`](Papers/GAN/Curve.lean#L49)
- [`norm_arc`](Papers/GAN/Curve.lean#L53)
- [`bounded`](Papers/GAN/Curve.lean#L60)
- [`trapped`](Papers/GAN/Curve.lean#L75)

## [Papers.GAN.Main](Papers/GAN/Main.lean)


## [Papers.GAN.Obstruction](Papers/GAN/Obstruction.lean)

- [`slack`](Papers/GAN/Obstruction.lean#L13)
- [`step_bound`](Papers/GAN/Obstruction.lean#L23)
- [`stuck`](Papers/GAN/Obstruction.lean#L49)
- [`fails`](Papers/GAN/Obstruction.lean#L63)
- [`entries_continuous`](Papers/GAN/Obstruction.lean#L74)
- [`norm_event`](Papers/GAN/Obstruction.lean#L90)
- [`gaussian_obstruction`](Papers/GAN/Obstruction.lean#L125)

## [Papers.GAN.Rate](Papers/GAN/Rate.lean)

- [`unique_recovery`](Papers/GAN/Rate.lean#L10)
- [`approximate_iterations`](Papers/GAN/Rate.lean#L28)
- [`linear_rate`](Papers/GAN/Rate.lean#L53)

## [Papers.GAN.Recovery](Papers/GAN/Recovery.lean)

- [`residual`](Papers/GAN/Recovery.lean#L12)
- [`slack_example`](Papers/GAN/Recovery.lean#L28)
- [`trajectory`](Papers/GAN/Recovery.lean#L33)
- [`nearest`](Papers/GAN/Recovery.lean#L64)
- [`gradient_spec`](Papers/GAN/Recovery.lean#L75)
- [`feasible`](Papers/GAN/Recovery.lean#L84)
- [`finite_error`](Papers/GAN/Recovery.lean#L90)
- [`converges`](Papers/GAN/Recovery.lean#L107)
- [`theorem22`](Papers/GAN/Recovery.lean#L129)
- [`gaussian`](Papers/GAN/Recovery.lean#L142)

## [Papers.GAN.Refutation](Papers/GAN/Refutation.lean)

- [`theorem22_refuted`](Papers/GAN/Refutation.lean#L10)

## [Papers.Generative.PGD](Papers/Generative/PGD.lean)

- [`projection`](Papers/Generative/PGD.lean#L8)
- [`theorem2`](Papers/Generative/PGD.lean#L16)
- [`pgd_path`](Papers/Generative/PGD.lean#L33)

## [Papers.Graph.Audit](Papers/Graph/Audit.lean)

- [`linear`](Papers/Graph/Audit.lean#L22)
- [`isometry`](Papers/Graph/Audit.lean#L26)
- [`collision`](Papers/Graph/Audit.lean#L48)
- [`impossible`](Papers/Graph/Audit.lean#L62)
- [`light`](Papers/Graph/Audit.lean#L74)
- [`heavy`](Papers/Graph/Audit.lean#L88)
- [`repairedHead`](Papers/Graph/Audit.lean#L101)

## [Papers.Graph.Boost](Papers/Graph/Boost.lean)

- [`mask_apply`](Papers/Graph/Boost.lean#L14)
- [`restrict_mem`](Papers/Graph/Boost.lean#L23)
- [`fixed`](Papers/Graph/Boost.lean#L26)
- [`inc`](Papers/Graph/Boost.lean#L33)
- [`pairing`](Papers/Graph/Boost.lean#L37)
- [`energy`](Papers/Graph/Boost.lean#L46)
- [`monotone`](Papers/Graph/Boost.lean#L55)
- [`gain`](Papers/Graph/Boost.lean#L60)
- [`boost_mem`](Papers/Graph/Boost.lean#L87)
- [`decay`](Papers/Graph/Boost.lean#L95)
- [`boosted`](Papers/Graph/Boost.lean#L110)

## [Papers.Graph.Certified](Papers/Graph/Certified.lean)

- [`gap_exists`](Papers/Graph/Certified.lean#L11)
- [`remaining`](Papers/Graph/Certified.lean#L26)
- [`cut_oracle`](Papers/Graph/Certified.lean#L63)
- [`enough`](Papers/Graph/Certified.lean#L76)
- [`search_depth`](Papers/Graph/Certified.lean#L85)
- [`certifiedRecovery`](Papers/Graph/Certified.lean#L95)

## [Papers.Graph.Coding](Papers/Graph/Coding.lean)

- [`load_cost`](Papers/Graph/Coding.lean#L16)
- [`zeros`](Papers/Graph/Coding.lean#L35)
- [`encode_walk`](Papers/Graph/Coding.lean#L46)
- [`pack`](Papers/Graph/Coding.lean#L74)
- [`peel`](Papers/Graph/Coding.lean#L89)
- [`no_roots`](Papers/Graph/Coding.lean#L105)
- [`serialize`](Papers/Graph/Coding.lean#L111)
- [`pad`](Papers/Graph/Coding.lean#L131)
- [`cover_budget`](Papers/Graph/Coding.lean#L139)
- [`theorem13`](Papers/Graph/Coding.lean#L159)
- [`atMost`](Papers/Graph/Coding.lean#L182)

## [Papers.Graph.Cuts](Papers/Graph/Cuts.lean)

- [`root_step`](Papers/Graph/Cuts.lean#L24)
- [`link_step`](Papers/Graph/Cuts.lean#L44)
- [`comparison`](Papers/Graph/Cuts.lean#L67)
- [`balance`](Papers/Graph/Cuts.lean#L99)
- [`lower`](Papers/Graph/Cuts.lean#L107)
- [`tight_sum`](Papers/Graph/Cuts.lean#L127)
- [`upper`](Papers/Graph/Cuts.lean#L145)
- [`spent_le`](Papers/Graph/Cuts.lean#L175)
- [`spent_sum`](Papers/Graph/Cuts.lean#L181)
- [`feasible_nodes`](Papers/Graph/Cuts.lean#L208)
- [`paid_nodes`](Papers/Graph/Cuts.lean#L213)
- [`approximation`](Papers/Graph/Cuts.lean#L227)

## [Papers.Graph.Decoder](Papers/Graph/Decoder.lean)

- [`runStep`](Papers/Graph/Decoder.lean#L20)
- [`stopTime`](Papers/Graph/Decoder.lean#L30)
- [`decoder`](Papers/Graph/Decoder.lean#L43)
- [`maximizing`](Papers/Graph/Decoder.lean#L59)
- [`reference`](Papers/Graph/Decoder.lean#L70)

## [Papers.Graph.Dual](Papers/Graph/Dual.lean)

- [`lemma21`](Papers/Graph/Dual.lean#L18)
- [`lemma24_stage`](Papers/Graph/Dual.lean#L39)
- [`lemma22`](Papers/Graph/Dual.lean#L59)
- [`weak`](Papers/Graph/Dual.lean#L70)
- [`lemma23`](Papers/Graph/Dual.lean#L89)
- [`lemma24`](Papers/Graph/Dual.lean#L95)
- [`theorem25`](Papers/Graph/Dual.lean#L101)
- [`oracle`](Papers/Graph/Dual.lean#L105)

## [Papers.Graph.Events](Papers/Graph/Events.lean)

- [`startClock`](Papers/Graph/Events.lean#L11)
- [`advanceClock`](Papers/Graph/Events.lean#L13)
- [`clockValue`](Papers/Graph/Events.lean#L19)
- [`deactivate`](Papers/Graph/Events.lean#L23)
- [`activeMerge`](Papers/Graph/Events.lean#L34)
- [`dormantMerge`](Papers/Graph/Events.lean#L41)
- [`reactivate`](Papers/Graph/Events.lean#L48)
- [`theorem26`](Papers/Graph/Events.lean#L60)
- [`separation`](Papers/Graph/Events.lean#L70)
- [`noMiss`](Papers/Graph/Events.lean#L82)
- [`noCross`](Papers/Graph/Events.lean#L87)
- [`activeParity`](Papers/Graph/Events.lean#L92)
- [`perEdge`](Papers/Graph/Events.lean#L107)
- [`pairCount`](Papers/Graph/Events.lean#L124)
- [`corollary27`](Papers/Graph/Events.lean#L136)

## [Papers.Graph.Forest](Papers/Graph/Forest.lean)

- [`forest_size`](Papers/Graph/Forest.lean#L20)
- [`size_bound`](Papers/Graph/Forest.lean#L30)
- [`extend`](Papers/Graph/Forest.lean#L34)
- [`merge`](Papers/Graph/Forest.lean#L53)
- [`feasible`](Papers/Graph/Forest.lean#L71)
- [`unpack`](Papers/Graph/Forest.lean#L80)
- [`complement`](Papers/Graph/Forest.lean#L94)
- [`theorem11`](Papers/Graph/Forest.lean#L122)
- [`theorem9`](Papers/Graph/Forest.lean#L134)
- [`empty_model`](Papers/Graph/Forest.lean#L164)
- [`graphHead`](Papers/Graph/Forest.lean#L167)
- [`graphTail`](Papers/Graph/Forest.lean#L180)
- [`graphRecovery`](Papers/Graph/Forest.lean#L196)

## [Papers.Graph.Growth.Algorithm](Papers/Graph/Growth/Algorithm.lean)

- [`expire`](Papers/Graph/Growth/Algorithm.lean#L12)
- [`contract`](Papers/Graph/Growth/Algorithm.lean#L18)
- [`roots`](Papers/Graph/Growth/Algorithm.lean#L51)
- [`correctness`](Papers/Graph/Growth/Algorithm.lean#L58)

## [Papers.Graph.Growth.Charge](Papers/Graph/Growth/Charge.lean)

- [`count_nodes`](Papers/Graph/Growth/Charge.lean#L12)
- [`handshake`](Papers/Graph/Growth/Charge.lean#L19)
- [`upper`](Papers/Graph/Growth/Charge.lean#L36)
- [`rate_pos`](Papers/Graph/Growth/Charge.lean#L57)
- [`lower`](Papers/Graph/Growth/Charge.lean#L60)
- [`loss_sub`](Papers/Graph/Growth/Charge.lean#L85)
- [`edge_sub`](Papers/Graph/Growth/Charge.lean#L91)
- [`lift_time`](Papers/Graph/Growth/Charge.lean#L101)

## [Papers.Graph.Growth.Expand](Papers/Graph/Growth/Expand.lean)

- [`preimage`](Papers/Graph/Growth/Expand.lean#L7)
- [`splitArc`](Papers/Graph/Growth/Expand.lean#L12)
- [`restore`](Papers/Graph/Growth/Expand.lean#L20)
- [`old_tidy`](Papers/Graph/Growth/Expand.lean#L66)
- [`restore_tidy`](Papers/Graph/Growth/Expand.lean#L73)

## [Papers.Graph.Growth.Forest](Papers/Graph/Growth/Forest.lean)

- [`Arc.rev`](Papers/Graph/Growth/Forest.lean#L13)
- [`sum_nil`](Papers/Graph/Growth/Forest.lean#L19)
- [`sum_cons`](Papers/Graph/Growth/Forest.lean#L20)
- [`sum_perm`](Papers/Graph/Growth/Forest.lean#L22)
- [`sum_eq`](Papers/Graph/Growth/Forest.lean#L24)
- [`ends_mem`](Papers/Graph/Growth/Forest.lean#L45)
- [`bucket_ne`](Papers/Graph/Growth/Forest.lean#L70)
- [`shrink`](Papers/Graph/Growth/Forest.lean#L73)
- [`no_incident`](Papers/Graph/Growth/Forest.lean#L83)
- [`degree_zero`](Papers/Graph/Growth/Forest.lean#L89)
- [`same_degree`](Papers/Graph/Growth/Forest.lean#L98)
- [`dormant_missing`](Papers/Graph/Growth/Forest.lean#L108)
- [`no_touch`](Papers/Graph/Growth/Forest.lean#L115)
- [`unaltered`](Papers/Graph/Growth/Forest.lean#L134)

## [Papers.Graph.Growth.Gaussian](Papers/Graph/Growth/Gaussian.lean)

- [`mgf`](Papers/Graph/Growth/Gaussian.lean#L12)
- [`product`](Papers/Graph/Growth/Gaussian.lean#L29)
- [`moment_le_rate`](Papers/Graph/Growth/Gaussian.lean#L43)
- [`upper_const`](Papers/Graph/Growth/Gaussian.lean#L60)
- [`lower_const`](Papers/Graph/Growth/Gaussian.lean#L62)
- [`chernoff_rate`](Papers/Graph/Growth/Gaussian.lean#L68)
- [`chernoff`](Papers/Graph/Growth/Gaussian.lean#L93)

## [Papers.Graph.Growth.IID](Papers/Graph/Growth/IID.lean)

- [`char_row`](Papers/Graph/Growth/IID.lean#L16)
- [`row_normal`](Papers/Graph/Growth/IID.lean#L47)
- [`iid_law`](Papers/Graph/Growth/IID.lean#L69)
- [`sample_size`](Papers/Graph/Growth/IID.lean#L96)
- [`iid_recovery`](Papers/Graph/Growth/IID.lean#L119)

## [Papers.Graph.Growth.Net](Papers/Graph/Growth/Net.lean)

- [`pack_size`](Papers/Graph/Growth/Net.lean#L14)
- [`net`](Papers/Graph/Growth/Net.lean#L22)
- [`unit_bound`](Papers/Graph/Growth/Net.lean#L52)

## [Papers.Graph.Growth.Progress](Papers/Graph/Growth/Progress.lean)

- [`active_end`](Papers/Graph/Growth/Progress.lean#L11)
- [`earliest`](Papers/Graph/Growth/Progress.lean#L19)
- [`fewer`](Papers/Graph/Growth/Progress.lean#L54)
- [`exists_run`](Papers/Graph/Growth/Progress.lean#L60)
- [`solve`](Papers/Graph/Growth/Progress.lean#L93)

## [Papers.Graph.Growth.Prune](Papers/Graph/Growth/Prune.lean)

- [`loss_pool`](Papers/Graph/Growth/Prune.lean#L12)
- [`competitor`](Papers/Graph/Growth/Prune.lean#L28)
- [`undo`](Papers/Graph/Growth/Prune.lean#L57)

## [Papers.Graph.Growth.Recovery](Papers/Graph/Growth/Recovery.lean)

- [`symmetric`](Papers/Graph/Growth/Recovery.lean#L13)
- [`realize`](Papers/Graph/Growth/Recovery.lean#L17)
- [`represent`](Papers/Graph/Growth/Recovery.lean#L27)
- [`fees`](Papers/Graph/Growth/Recovery.lean#L40)
- [`penalty`](Papers/Graph/Growth/Recovery.lean#L50)
- [`root_limit`](Papers/Graph/Growth/Recovery.lean#L55)
- [`theorem5`](Papers/Graph/Growth/Recovery.lean#L63)
- [`produce`](Papers/Graph/Growth/Recovery.lean#L81)
- [`answer_spec`](Papers/Graph/Growth/Recovery.lean#L96)
- [`gw`](Papers/Graph/Growth/Recovery.lean#L102)
- [`recovery`](Papers/Graph/Growth/Recovery.lean#L139)

## [Papers.Graph.Growth.Uniform](Papers/Graph/Growth/Uniform.lean)

- [`scaled`](Papers/Graph/Growth/Uniform.lean#L22)
- [`one_point`](Papers/Graph/Growth/Uniform.lean#L26)
- [`dimension`](Papers/Graph/Growth/Uniform.lean#L56)
- [`net_rip`](Papers/Graph/Growth/Uniform.lean#L71)
- [`subspace`](Papers/Graph/Growth/Uniform.lean#L95)
- [`fixed_space`](Papers/Graph/Growth/Uniform.lean#L116)
- [`uniform`](Papers/Graph/Growth/Uniform.lean#L127)
- [`theorem3`](Papers/Graph/Growth/Uniform.lean#L137)

## [Papers.Graph.Heap](Papers/Graph/Heap.lean)

- [`shift_spec`](Papers/Graph/Heap.lean#L32)
- [`min_key`](Papers/Graph/Heap.lean#L40)
- [`exponential`](Papers/Graph/Heap.lean#L53)
- [`rank_log`](Papers/Graph/Heap.lean#L65)
- [`balance_spec`](Papers/Graph/Heap.lean#L72)
- [`meld_spec`](Papers/Graph/Heap.lean#L97)
- [`comparisons`](Papers/Graph/Heap.lean#L144)

## [Papers.Graph.Recovery](Papers/Graph/Recovery.lean)

- [`near`](Papers/Graph/Recovery.lean#L27)
- [`geometry`](Papers/Graph/Recovery.lean#L35)
- [`identify`](Papers/Graph/Recovery.lean#L46)
- [`contraction`](Papers/Graph/Recovery.lean#L84)
- [`theorem12`](Papers/Graph/Recovery.lean#L123)

## [Papers.Graph.Runtime](Papers/Graph/Runtime.lean)

- [`path_spec`](Papers/Graph/Runtime.lean#L14)
- [`lookup`](Papers/Graph/Runtime.lean#L20)
- [`structural`](Papers/Graph/Runtime.lean#L35)
- [`theorem28`](Papers/Graph/Runtime.lean#L56)
- [`fast`](Papers/Graph/Runtime.lean#L71)
- [`rounds`](Papers/Graph/Runtime.lean#L87)
- [`nearlyLinear`](Papers/Graph/Runtime.lean#L102)

## [Papers.Graph.Sampling](Papers/Graph/Sampling.lean)

- [`repeated`](Papers/Graph/Sampling.lean#L13)
- [`envelope`](Papers/Graph/Sampling.lean#L25)
- [`union_of_enlarged`](Papers/Graph/Sampling.lean#L34)
- [`sampling`](Papers/Graph/Sampling.lean#L41)

## [Papers.Graph.Search](Papers/Graph/Search.lean)

- [`bisection`](Papers/Graph/Search.lean#L14)
- [`gwHead`](Papers/Graph/Search.lean#L68)
- [`leftHead`](Papers/Graph/Search.lean#L73)
- [`head_search_correct`](Papers/Graph/Search.lean#L88)
- [`lemma14`](Papers/Graph/Search.lean#L152)
- [`tail_search_correct`](Papers/Graph/Search.lean#L169)

## [Papers.Graph.Tour](Papers/Graph/Tour.lean)

- [`walk_info`](Papers/Graph/Tour.lean#L14)
- [`walk_tree`](Papers/Graph/Tour.lean#L19)
- [`detour`](Papers/Graph/Tour.lean#L28)
- [`splice`](Papers/Graph/Tour.lean#L51)
- [`double_tour`](Papers/Graph/Tour.lean#L65)
- [`add_prize`](Papers/Graph/Tour.lean#L77)
- [`insert_prize`](Papers/Graph/Tour.lean#L81)
- [`scan`](Papers/Graph/Tour.lean#L94)
- [`lemma10`](Papers/Graph/Tour.lean#L115)
- [`join_spans`](Papers/Graph/Tour.lean#L134)
- [`lemma16`](Papers/Graph/Tour.lean#L148)
- [`augment`](Papers/Graph/Tour.lean#L181)
- [`recover_weight`](Papers/Graph/Tour.lean#L192)
- [`canPrune`](Papers/Graph/Tour.lean#L205)
- [`corrected11`](Papers/Graph/Tour.lean#L235)

## [Papers.ModelCS.Deterministic](Papers/ModelCS/Deterministic.lean)

- [`identify`](Papers/ModelCS/Deterministic.lean#L12)
- [`estimate`](Papers/ModelCS/Deterministic.lean#L29)
- [`contraction`](Papers/ModelCS/Deterministic.lean#L70)
- [`theorem4`](Papers/ModelCS/Deterministic.lean#L94)
- [`iht`](Papers/ModelCS/Deterministic.lean#L111)
- [`harmonicTail`](Papers/ModelCS/Deterministic.lean#L140)
- [`tail_bound`](Papers/ModelCS/Deterministic.lean#L152)
- [`compressible`](Papers/ModelCS/Deterministic.lean#L163)
- [`ramp_block`](Papers/ModelCS/Deterministic.lean#L181)
- [`theorem3`](Papers/ModelCS/Deterministic.lean#L207)
- [`theorem5`](Papers/ModelCS/Deterministic.lean#L224)
- [`next_group`](Papers/ModelCS/Deterministic.lean#L245)
- [`theorem6`](Papers/ModelCS/Deterministic.lean#L262)

## [Papers.Rate](Papers/Rate.lean)

- [`geometric_budget`](Papers/Rate.lean#L4)
- [`geometric_floor`](Papers/Rate.lean#L16)

## [Papers.Restricted](Papers/Restricted.lean)

- [`adjoint`](Papers/Restricted.lean#L15)
- [`defect`](Papers/Restricted.lean#L23)
- [`sandwich`](Papers/Restricted.lean#L31)
- [`inverse`](Papers/Restricted.lean#L37)
- [`pseudo`](Papers/Restricted.lean#L53)
- [`leakage`](Papers/Restricted.lean#L68)
- [`merger`](Papers/Restricted.lean#L84)

## [Papers.GAN.Boundary](Papers/GAN/Boundary.lean)

- [`shell_null`](Papers/GAN/Boundary.lean#L8)
- [`one_secant`](Papers/GAN/Boundary.lean#L42)
- [`zero_slack_obstruction`](Papers/GAN/Boundary.lean#L65)
