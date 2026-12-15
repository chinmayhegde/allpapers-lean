import Papers.Core

open scoped InnerProductSpace
namespace Papers.Kaczmarz
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One row, represented by its unit normal and normalized right-hand side. -/
def relax (ω : ℝ) (r : E × ℝ) (x : E) : E :=
  x - (ω*(⟪x,r.1⟫_ℝ-r.2)) • r.1

theorem row {ω : ℝ} (hω : ω ∈ Set.Icc (0:ℝ) 2) {r : E × ℝ}
    (unit : ‖r.1‖ = 1) (x y : E) : ‖relax ω r x-relax ω r y‖ ≤ ‖x-y‖ := by
  have eq : relax ω r x-relax ω r y = x-y-(ω*⟪x-y,r.1⟫_ℝ) • r.1 := by
    unfold relax
    rw [sub_sub_sub_comm,← sub_smul,← mul_sub,sub_sub_sub_cancel_right,inner_sub_left]
  rw [eq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,unit,mul_one,
    Real.norm_eq_abs,sq_abs]
  linarith only [mul_nonneg (mul_nonneg hω.1 (sub_nonneg.mpr hω.2))
    (sq_nonneg ⟪x-y,r.1⟫_ℝ)]

theorem path {ω : ℝ} (hω : ω ∈ Set.Icc (0:ℝ) 2) (rs : List (E × ℝ))
    (unit : ∀ r ∈ rs, ‖r.1‖ = 1) (x y : E) :
    ‖rs.foldr (relax ω) x - rs.foldr (relax ω) y‖ ≤ ‖x-y‖ := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    exact (row hω (unit r (by simp)) _ _).trans (ih (fun s hs => unit s (by simp [hs])))

theorem pooled {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (Q : ι → E → E)
    (lip : ∀ i x y, ‖Q i x-Q i y‖ ≤ ‖x-y‖) (x y : E) :
    ‖(∑ i, w i • Q i x) - ∑ i, w i • Q i y‖ ≤ ‖x-y‖ := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, w i * ‖x-y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (lip i x y) (hw i)
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

theorem dissipation {r : E × ℝ} (unit : ‖r.1‖ = 1) {u : E}
    (consistent : ⟪u,r.1⟫_ℝ = r.2) (ω : ℝ) (x : E) :
    ‖relax ω r x-u‖^2 =
      ‖x-u‖^2 - ω*(2-ω)*(⟪x,r.1⟫_ℝ-r.2)^2 := by
  unfold relax
  rw [sub_right_comm,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,
    consistent,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem strict_path {ω : ℝ} (hω : 0 < ω) (hu : ω < 2) (rs : List (E × ℝ)) (x u : E)
    (unit : ∀ r ∈ rs, ‖r.1‖ = 1) (sol : ∀ r ∈ rs, ⟪u,r.1⟫_ℝ = r.2) :
    ‖rs.foldr (relax ω) x - u‖ ≤ ‖x-u‖ ∧
    (‖x-u‖ ≤ ‖rs.foldr (relax ω) x-u‖ →
      rs.foldr (relax ω) x = x ∧ ∀ r ∈ rs, ⟪x,r.1⟫_ℝ = r.2) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨le,eq⟩ := ih (fun s hs => unit s (by simp [hs])) (fun s hs => sol s (by simp [hs]))
    let z := rs.foldr (relax ω) x
    have h := dissipation (unit r (by simp)) (sol r (by simp)) ω z
    have hp := mul_pos hω (sub_pos.mpr hu)
    have step : ‖relax ω r z-u‖ ≤ ‖z-u‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [h]; exact sub_le_self _ (mul_nonneg hp.le (sq_nonneg _))
    refine ⟨step.trans le,fun rev => ?_⟩
    obtain ⟨fix,ok⟩ := eq (rev.trans step)
    have same := le_antisymm step (le.trans rev)
    rw [same] at h
    have roweq : ⟪z,r.1⟫_ℝ = r.2 := by
      by_contra ne
      linarith only [h,mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    change z = x at fix
    change relax ω r z = x ∧ _
    constructor
    · simp [relax,roweq,fix ▸ roweq,fix]
    intro s hs
    rcases List.mem_cons.mp hs with rfl|a
    · exact fix ▸ roweq
    exact ok _ a
end Papers.Kaczmarz
