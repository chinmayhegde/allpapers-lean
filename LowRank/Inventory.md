# LowRank

Each module below belongs to this build, including shared results.

## [Papers.Core](Papers/Core.lean)

- [`iterate_bound`](Papers/Core.lean#L12)
- [`cancel_sq`](Papers/Core.lean#L21)
- [`triangle`](Papers/Core.lean#L30)
- [`prune`](Papers/Core.lean#L33)
- [`sq_triangle`](Papers/Core.lean#L39)
- [`RIP.cross`](Papers/Core.lean#L49)
- [`RIP.noise`](Papers/Core.lean#L64)

## [Papers.LowRank.Main](Papers/LowRank/Main.lean)

- [`maple`](Papers/LowRank/Main.lean#L10)
- [`maple_path`](Papers/LowRank/Main.lean#L28)
- [`tail_of_comparison`](Papers/LowRank/Main.lean#L41)
- [`accuracy`](Papers/LowRank/Main.lean#L45)

## [Papers.Rate](Papers/Rate.lean)

- [`geometric_budget`](Papers/Rate.lean#L4)
- [`geometric_floor`](Papers/Rate.lean#L16)

## [Papers.LowRank.Curvature](Papers/LowRank/Curvature.lean)

- [`link_lower`](Papers/LowRank/Curvature.lean#L10)
- [`loss`](Papers/LowRank/Curvature.lean#L40)
- [`remainder`](Papers/LowRank/Curvature.lean#L43)
- [`sensing_curvature`](Papers/LowRank/Curvature.lean#L58)

## [Papers.LowRank.Descent](Papers/LowRank/Descent.lean)

- [`compress_inner`](Papers/LowRank/Descent.lean#L10)
- [`Restricted`](Papers/LowRank/Descent.lean#L17)
- [`restricted_gradient`](Papers/LowRank/Descent.lean#L25)
- [`nested_projection`](Papers/LowRank/Descent.lean#L62)
- [`col`](Papers/LowRank/Descent.lean#L70)
- [`col_mem`](Papers/LowRank/Descent.lean#L73)
- [`joint`](Papers/LowRank/Descent.lean#L76)
- [`joint_dim`](Papers/LowRank/Descent.lean#L78)
- [`cut_rank`](Papers/LowRank/Descent.lean#L88)
- [`sqrt_upper`](Papers/LowRank/Descent.lean#L101)
- [`spectral_step`](Papers/LowRank/Descent.lean#L108)

## [Papers.LowRank.Failure](Papers/LowRank/Failure.lean)

- [`compress`](Papers/LowRank/Failure.lean#L9)
- [`spectral_cut`](Papers/LowRank/Failure.lean#L12)
- [`residual_lower`](Papers/LowRank/Failure.lean#L35)
- [`spike`](Papers/LowRank/Failure.lean#L47)
- [`spike_error`](Papers/LowRank/Failure.lean#L51)
- [`cut_error`](Papers/LowRank/Failure.lean#L64)
- [`cut_residual`](Papers/LowRank/Failure.lean#L78)
- [`Plane50`](Papers/LowRank/Failure.lean#L92)
- [`tail_only_counterexample`](Papers/LowRank/Failure.lean#L96)

## [Papers.LowRank.Oversampling](Papers/LowRank/Oversampling.lean)

- [`cut`](Papers/LowRank/Oversampling.lean#L10)
- [`pay_tail`](Papers/LowRank/Oversampling.lean#L13)
- [`oversampled`](Papers/LowRank/Oversampling.lean#L28)
- [`excess`](Papers/LowRank/Oversampling.lean#L70)
- [`spectral_bound`](Papers/LowRank/Oversampling.lean#L72)
- [`exact_truncation`](Papers/LowRank/Oversampling.lean#L110)

## [Papers.LowRank.Rates](Papers/LowRank/Rates.lean)

- [`factor`](Papers/LowRank/Rates.lean#L8)
- [`interval_failure`](Papers/LowRank/Rates.lean#L13)
- [`contract_optimal`](Papers/LowRank/Rates.lean#L26)
- [`contract_rank`](Papers/LowRank/Rates.lean#L37)
- [`positive_step`](Papers/LowRank/Rates.lean#L59)

## [Papers.LowRank.Scores](Papers/LowRank/Scores.lean)

- [`projected_score`](Papers/LowRank/Scores.lean#L13)
- [`covariance_score`](Papers/LowRank/Scores.lean#L29)
- [`score`](Papers/LowRank/Scores.lean#L48)
- [`readings`](Papers/LowRank/Scores.lean#L52)
- [`sensing_score`](Papers/LowRank/Scores.lean#L57)
- [`sensing_budget`](Papers/LowRank/Scores.lean#L93)

## [Papers.LowRank.Truncation](Papers/LowRank/Truncation.lean)

- [`Columns`](Papers/LowRank/Truncation.lean#L13)
- [`weight`](Papers/LowRank/Truncation.lean#L16)
- [`project_le`](Papers/LowRank/Truncation.lean#L18)
- [`weight_sum`](Papers/LowRank/Truncation.lean#L21)
- [`head_loss`](Papers/LowRank/Truncation.lean#L33)
- [`tail_loss`](Papers/LowRank/Truncation.lean#L47)

## [Papers.LowRank.Weyl](Papers/LowRank/Weyl.lean)

- [`SingularSystem`](Papers/LowRank/Weyl.lean#L10)
- [`directions`](Papers/LowRank/Weyl.lean#L17)
- [`directions_dim`](Papers/LowRank/Weyl.lean#L20)
- [`outside_zero`](Papers/LowRank/Weyl.lean#L25)
- [`singular_energy`](Papers/LowRank/Weyl.lean#L37)
- [`large_space`](Papers/LowRank/Weyl.lean#L47)
- [`small_space`](Papers/LowRank/Weyl.lean#L57)
- [`weyl_one_side`](Papers/LowRank/Weyl.lean#L69)
- [`weyl`](Papers/LowRank/Weyl.lean#L88)

## [Papers.Ball](Papers/Ball.lean)

- [`Pack`](Papers/Ball.lean#L10)
- [`pack_size`](Papers/Ball.lean#L13)
- [`net`](Papers/Ball.lean#L65)

## [Papers.LowRank.Clipping](Papers/LowRank/Clipping.lean)

- [`Clips`](Papers/LowRank/Clipping.lean#L14)
- [`Clips.feasible`](Papers/LowRank/Clipping.lean#L21)
- [`multiplier`](Papers/LowRank/Clipping.lean#L48)
- [`Clips.tail`](Papers/LowRank/Clipping.lean#L50)
- [`ClipPath`](Papers/LowRank/Clipping.lean#L68)
- [`ClipPath.valid`](Papers/LowRank/Clipping.lean#L71)

## [Papers.LowRank.Covariance](Papers/LowRank/Covariance.lean)

- [`ball_tail`](Papers/LowRank/Covariance.lean#L11)
- [`union_cost`](Papers/LowRank/Covariance.lean#L31)
- [`white_covariance`](Papers/LowRank/Covariance.lean#L49)
- [`covariance_tail`](Papers/LowRank/Covariance.lean#L85)

## [Papers.LowRank.Domain](Papers/LowRank/Domain.lean)

- [`no_global_precision_curvature`](Papers/LowRank/Domain.lean#L7)
- [`diagonal_max_failure`](Papers/LowRank/Domain.lean#L18)

## [Papers.LowRank.ExactPath](Papers/LowRank/ExactPath.lean)

- [`stepLength`](Papers/LowRank/ExactPath.lean#L14)
- [`stepFactor`](Papers/LowRank/ExactPath.lean#L15)
- [`exact_precision`](Papers/LowRank/ExactPath.lean#L20)

## [Papers.LowRank.GaussianScore](Papers/LowRank/GaussianScore.lean)

- [`empirical`](Papers/LowRank/GaussianScore.lean#L12)
- [`precision_tail`](Papers/LowRank/GaussianScore.lean#L15)
- [`gaussian_score`](Papers/LowRank/GaussianScore.lean#L24)

## [Papers.LowRank.Hessian](Papers/LowRank/Hessian.lean)

- [`psd_scale`](Papers/LowRank/Hessian.lean#L14)
- [`psd_tensor`](Papers/LowRank/Hessian.lean#L23)
- [`tensor_mono`](Papers/LowRank/Hessian.lean#L34)
- [`inverse_window`](Papers/LowRank/Hessian.lean#L42)
- [`information`](Papers/LowRank/Hessian.lean#L65)
- [`information_bounds`](Papers/LowRank/Hessian.lean#L67)
- [`information_action`](Papers/LowRank/Hessian.lean#L79)

## [Papers.LowRank.Iterates](Papers/LowRank/Iterates.lean)

- [`radius`](Papers/LowRank/Iterates.lean#L11)
- [`radius_bound`](Papers/LowRank/Iterates.lean#L13)
- [`shift_window`](Papers/LowRank/Iterates.lean#L22)
- [`ValidPath`](Papers/LowRank/Iterates.lean#L36)
- [`Certified`](Papers/LowRank/Iterates.lean#L41)
- [`certified_path`](Papers/LowRank/Iterates.lean#L48)

## [Papers.LowRank.Likelihood](Papers/LowRank/Likelihood.lean)

- [`det_at_one`](Papers/LowRank/Likelihood.lean#L13)
- [`likelihood`](Papers/LowRank/Likelihood.lean#L45)
- [`precisionScore`](Papers/LowRank/Likelihood.lean#L47)
- [`likelihood_deriv`](Papers/LowRank/Likelihood.lean#L49)
- [`precisionScore_deriv`](Papers/LowRank/Likelihood.lean#L65)

## [Papers.LowRank.LocalStep](Papers/LowRank/LocalStep.lean)

- [`flat_square`](Papers/LowRank/LocalStep.lean#L12)
- [`trace_pair`](Papers/LowRank/LocalStep.lean#L23)
- [`score_strong`](Papers/LowRank/LocalStep.lean#L35)
- [`project_difference`](Papers/LowRank/LocalStep.lean#L49)
- [`localScore`](Papers/LowRank/LocalStep.lean#L59)
- [`TailStep`](Papers/LowRank/LocalStep.lean#L64)
- [`precision_step`](Papers/LowRank/LocalStep.lean#L67)

## [Papers.LowRank.MatrixScores](Papers/LowRank/MatrixScores.lean)

- [`columns`](Papers/LowRank/MatrixScores.lean#L12)
- [`dim`](Papers/LowRank/MatrixScores.lean#L17)
- [`column_action`](Papers/LowRank/MatrixScores.lean#L19)
- [`column_bound`](Papers/LowRank/MatrixScores.lean#L29)
- [`rank_frobenius`](Papers/LowRank/MatrixScores.lean#L35)
- [`spectral_frobenius`](Papers/LowRank/MatrixScores.lean#L47)
- [`matrix_score`](Papers/LowRank/MatrixScores.lean#L57)

## [Papers.LowRank.Moments](Papers/LowRank/Moments.lean)

- [`factor`](Papers/LowRank/Moments.lean#L9)
- [`moment`](Papers/LowRank/Moments.lean#L10)
- [`mgf`](Papers/LowRank/Moments.lean#L12)
- [`standard`](Papers/LowRank/Moments.lean#L26)
- [`test`](Papers/LowRank/Moments.lean#L27)
- [`product`](Papers/LowRank/Moments.lean#L29)
- [`moment_le_rate`](Papers/LowRank/Moments.lean#L41)
- [`chernoff_rate`](Papers/LowRank/Moments.lean#L59)

## [Papers.LowRank.Net](Papers/LowRank/Net.lean)

- [`quadratic_net`](Papers/LowRank/Net.lean#L9)

## [Papers.LowRank.Precision](Papers/LowRank/Precision.lean)

- [`scoreLevel`](Papers/LowRank/Precision.lean#L15)
- [`gaussian_path`](Papers/LowRank/Precision.lean#L20)
- [`eighth_power`](Papers/LowRank/Precision.lean#L41)

## [Papers.LowRank.Projections](Papers/LowRank/Projections.lean)

- [`Vec`](Papers/LowRank/Projections.lean#L7)
- [`rowLaw`](Papers/LowRank/Projections.lean#L10)
- [`row_probability`](Papers/LowRank/Projections.lean#L13)
- [`dot`](Papers/LowRank/Projections.lean#L16)
- [`char_row`](Papers/LowRank/Projections.lean#L18)
- [`row_normal`](Papers/LowRank/Projections.lean#L49)
- [`iid`](Papers/LowRank/Projections.lean#L53)
- [`iid_probability`](Papers/LowRank/Projections.lean#L56)
- [`projections`](Papers/LowRank/Projections.lean#L59)

## [Papers.LowRank.Rotate](Papers/LowRank/Rotate.lean)

- [`gram_trace`](Papers/LowRank/Rotate.lean#L12)
- [`rotate`](Papers/LowRank/Rotate.lean#L20)
- [`rotate_columns`](Papers/LowRank/Rotate.lean#L35)
- [`rotate_norm`](Papers/LowRank/Rotate.lean#L44)
- [`rotate_mem`](Papers/LowRank/Rotate.lean#L53)
- [`rotate_project`](Papers/LowRank/Rotate.lean#L58)

## [Papers.LowRank.Sandwich](Papers/LowRank/Sandwich.lean)

- [`psd_criterion`](Papers/LowRank/Sandwich.lean#L11)
- [`scalar_action`](Papers/LowRank/Sandwich.lean#L19)
- [`norm_window`](Papers/LowRank/Sandwich.lean#L24)
- [`eigen_lower`](Papers/LowRank/Sandwich.lean#L42)
- [`inverse_norm`](Papers/LowRank/Sandwich.lean#L54)
- [`left_frob`](Papers/LowRank/Sandwich.lean#L73)
- [`adjoint_frob`](Papers/LowRank/Sandwich.lean#L83)
- [`score_smooth`](Papers/LowRank/Sandwich.lean#L89)

## [Papers.LowRank.Scale](Papers/LowRank/Scale.lean)

- [`scalar_scale_failure`](Papers/LowRank/Scale.lean#L9)

## [Papers.LowRank.Segment](Papers/LowRank/Segment.lean)

- [`unit_remainder`](Papers/LowRank/Segment.lean#L10)
- [`Window`](Papers/LowRank/Segment.lean#L36)
- [`Window.positive`](Papers/LowRank/Segment.lean#L39)
- [`Window.segment`](Papers/LowRank/Segment.lean#L49)
- [`score_trace_deriv`](Papers/LowRank/Segment.lean#L58)
- [`flat`](Papers/LowRank/Segment.lean#L64)
- [`information_quadratic`](Papers/LowRank/Segment.lean#L66)
- [`second_bounds`](Papers/LowRank/Segment.lean#L76)
- [`shift_line`](Papers/LowRank/Segment.lean#L87)
- [`likelihood_remainder`](Papers/LowRank/Segment.lean#L97)

## [Papers.LowRank.Selection](Papers/LowRank/Selection.lean)

- [`selection_tail`](Papers/LowRank/Selection.lean#L13)

## [Papers.LowRank.Signed](Papers/LowRank/Signed.lean)

- [`Selects`](Papers/LowRank/Signed.lean#L15)
- [`Selects.feasible`](Papers/LowRank/Signed.lean#L22)
- [`SignedPath`](Papers/LowRank/Signed.lean#L46)
- [`SignedPath.valid`](Papers/LowRank/Signed.lean#L49)
- [`signed_precision`](Papers/LowRank/Signed.lean#L75)

## [Papers.LowRank.Whitened](Papers/LowRank/Whitened.lean)

- [`variable_moment`](Papers/LowRank/Whitened.lean#L10)
- [`sample`](Papers/LowRank/Whitened.lean#L20)
- [`noise`](Papers/LowRank/Whitened.lean#L21)
- [`noise_symm`](Papers/LowRank/Whitened.lean#L24)
- [`noise_test`](Papers/LowRank/Whitened.lean#L27)
- [`unit_tail`](Papers/LowRank/Whitened.lean#L43)
