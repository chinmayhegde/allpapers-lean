import Papers.LowRank.Covariance

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
namespace Papers.LowRank

/-- At p=n=1, scaling the population variance defeats any proposed
scale-independent absolute covariance error, even for Gaussian data. -/
theorem scalar_scale_failure (c : ℝ) :
    ∃ v : ℝ, 0 < v ∧ 2 * ENNReal.ofReal (exp (-1)) <
      gaussianReal 0 1 {z | c < |(√v * z)^2 - v|} := by
  let μ := gaussianReal 0 1
  let E := fun n : ℕ => {z : ℝ | c < (n+1:ℝ)*|z^2-1|}
  have inc : Monotone E := by
    intro i j hij z hz
    change c < (i+1:ℝ)*|z^2-1| at hz
    change c < (j+1:ℝ)*|z^2-1|
    exact hz.trans_le (by gcongr)
  have full : μ (⋃ n, E n) = 1 := by
    have null : μ ({1,-1} : Set ℝ) = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero (Set.Finite.measure_zero (by simp) volume)
    have sub : ({1,-1} : Set ℝ)ᶜ ⊆ ⋃ n, E n := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hz
      have h : 0 < |z^2-1| := abs_pos.mpr (by
        rw [show z^2-1 = (z-1)*(z+1) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr hz.1) (by simpa [sub_neg_eq_add] using sub_ne_zero.mpr hz.2))
      obtain ⟨n,hn⟩ := exists_nat_gt (c/|z^2-1|)
      exact Set.mem_iUnion.mpr ⟨n,(div_lt_iff₀ h).mp (by linarith)⟩
    have a := measure_mono (μ := μ) sub
    rw [measure_compl (by measurability) (by simp [null]),null,tsub_zero,measure_univ] at a
    exact le_antisymm prob_le_one a
  have lt : 2 * ENNReal.ofReal (exp (-1)) < 1 := by
    have a : 2 * exp (-1) < 1 := by
      rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
      linarith [Real.exp_one_gt_d9]
    simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] using
      ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1) |>.mpr a
  have h := tendsto_measure_iUnion_atTop (μ := μ) inc
  rw [full] at h
  obtain ⟨n,hn⟩ := (h.eventually (lt_mem_nhds lt)).exists
  refine ⟨n+1,by positivity,?_⟩
  convert hn using 1
  congr 1
  ext z
  simp only [E, Set.mem_setOf_eq,mul_pow,sq_sqrt (by positivity : 0 ≤ (n+1:ℝ))]
  rw [show ((n+1:ℝ)*z^2-(n+1)) = (n+1)*(z^2-1) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n+1:ℝ))]

end Papers.LowRank
