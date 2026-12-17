import Papers.LowRank.Segment

namespace Papers.LowRank

/-- In (8) take p=1, S=1 and compare the feasible PSD points 0 and t.
The linear covariance term cancels against the score at zero. -/
theorem no_global_precision_curvature (m C : ℝ) (hm : 0 < m) :
    ∃ t : ℝ, 0 < t ∧
      (-Real.log (1+t)+(1+t)*C) - (-Real.log 1+1*C) - (C-1)*t < m/2*t^2 := by
  let t := 4/m
  have ht : 0 < t := by unfold t; positivity
  have eq : m/2*t^2 = 2*t := by unfold t; field_simp; ring
  refine ⟨t,ht,?_⟩
  rw [Real.log_one,eq]
  linarith [Real.log_nonneg (show 1 ≤ 1+t by linarith)]

/-- Diagonal entries of S=(2,1) and L=(0,1) in (25) and (29). -/
theorem diagonal_max_failure :
    max ((2:ℝ)+0) (1+1) < max (2:ℝ) 1 + max (0:ℝ) 1 := by norm_num

end Papers.LowRank
