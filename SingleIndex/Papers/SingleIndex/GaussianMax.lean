import Papers.SingleIndex.Sudakov

open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex.Gaussian
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] (v : I → E) {B : ℝ}

def rowNorm (x : E) := ‖fun i => ⟪v i,x⟫‖

theorem row_le (i : I) (x : E) : |⟪v i,x⟫| ≤ rowNorm v x := by
  simpa [rowNorm] using norm_le_pi_norm (fun j => ⟪v j,x⟫) i

theorem row_cap (hb : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (x : E) : rowNorm v x ≤ B*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _))

theorem row_sub (x y : E) : rowNorm v (x-y) ≤ rowNorm v x + rowNorm v y := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs,inner_sub_right]
  exact (abs_sub _ _).trans (add_le_add (row_le v i x) (row_le v i y))

theorem row_smul (t : ℝ) (ht : 0 < t) (x : E) : rowNorm v (t • x) = t * rowNorm v x := by
  have h : (fun i => ⟪v i, t • x⟫) = t • (fun i => ⟪v i,x⟫) := by
    funext i
    exact real_inner_smul_right _ _ _
  rw [rowNorm,h,norm_smul,Real.norm_eq_abs,abs_of_pos ht]; rfl

theorem row_continuous : Continuous (rowNorm v) := by unfold rowNorm; fun_prop

theorem shift_exp (x z : E) {r : ℝ} (hz : ‖z‖^2 ≤ 2*r) :
    (⟪z,x⟫ - 2*r + 1)*weight x ≤ exp (-r)*weight (x-z) := by
  unfold weight
  refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,norm_sub_sq_real,real_inner_comm x z]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_shift_sum (z : I → E) :
    Integrable (fun x => ∑ i, (weight (x-z i) + weight (x+z i))) ∧
    (∫ x, ∑ i, (weight (x-z i) + weight (x+z i))) =
      2 * Fintype.card I * (∫ x : E, weight x) := by
  have h := integrable_weight (E := E)
  simp only [sub_eq_add_neg]
  have hi (i : I) (_ : i ∈ univ) : Integrable (fun x => weight (x + -z i) + weight (x + z i)) := (h.comp_add_right (-z i)).add (h.comp_add_right (z i))
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  simp only [integral_add (h.comp_add_right _) (h.comp_add_right _),
    integral_add_right_eq_self, sum_const,card_univ,nsmul_eq_mul]
  ring

/-- Gaussian width of a symmetric hull with finitely many generators.
Averaging shifted densities proves the log-sum-exp bound directly. -/
theorem maximum [Nonempty I] (hb : 0 < B) (hv : ∀ i, ‖v i‖ ≤ B) :
    mean (rowNorm v) ≤ B * √(2*log (2*Fintype.card I)) := by
  let m : ℝ := Fintype.card I
  let r := log (2*m)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := I)
  have hr : 1 ≤ 2*r := by
    unfold r
    have hh := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2*m)
    linarith [log_two_gt_d9]
  have hp : 0 < r := by linarith
  let t := √(2*r)/B
  have ht : 0 < t := by unfold t; positivity
  let z (i : I) := t • v i
  have hnorm (i : I) : ‖z i‖^2 ≤ 2*r := by
    have h : ‖z i‖ ≤ √(2*r) := by
      rw [show z i = t • v i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (hv i) ht.le).trans_eq (div_mul_cancel₀ _ hb.ne')
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (sq_sqrt (by positivity))
  let F (x : E) := ∑ i, (weight (x-z i) + weight (x+z i))
  let A (x : E) := (2*r-1)*weight x + exp (-r)*F x
  have hpos (x : E) : 0 < weight x := exp_pos _
  have bound (x : E) : t * (rowNorm v x * weight x) ≤ A x := by
    have hs (i : I) (_ : i ∈ univ) : 0 ≤ weight (x-z i) + weight (x+z i) :=
      add_nonneg (hpos _).le (hpos _).le
    have hn : 0 ≤ A x := add_nonneg (mul_nonneg (by linarith) (hpos _).le)
      (mul_nonneg (exp_pos _).le (sum_nonneg hs))
    rw [← mul_assoc,← le_div_iff₀ (hpos x),mul_comm,← le_div_iff₀ ht]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (div_nonneg hn (hpos x).le) ht.le)).mpr
    intro i
    rw [Real.norm_eq_abs,le_div_iff₀ ht,le_div_iff₀ (hpos x)]
    have hu : weight (x-z i)+weight (x+z i) ≤ F x := single_le_sum hs (mem_univ i)
    have he := mul_le_mul_of_nonneg_left hu (exp_pos (-r)).le
    have h₁ := shift_exp x (z i) (hnorm i)
    have h₂ := shift_exp x (-z i) (by rw [norm_neg]; exact hnorm i)
    rw [inner_neg_left, sub_neg_eq_add] at h₂
    rw [show ⟪z i,x⟫ = t * ⟪v i,x⟫ from real_inner_smul_left _ _ _] at h₁ h₂
    unfold A
    rcases le_or_gt 0 ⟪v i,x⟫ with hh|hh
    · rw [abs_of_nonneg hh]
      linarith only [h₁,he,mul_nonneg (exp_pos (-r)).le (hpos (x+z i)).le]
    rw [abs_of_neg hh]
    linarith only [h₂,he,mul_nonneg (exp_pos (-r)).le (hpos (x-z i)).le]
  have hi := integrable_weighted (row_continuous v) (fun _ => norm_nonneg _) hb.le (row_cap v hb.le hv)
  obtain ⟨hiF,heF⟩ := weighted_shift_sum z
  have h₁ := (integrable_weight (E := E)).const_mul (2*r-1)
  have h₂ : Integrable (fun x => exp (-r)*F x) := hiF.const_mul _
  have h := integral_mono (hi.const_mul t) (h₁.add h₂) bound
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul] at h
  have eq : exp (-r) * (2*m) = 1 := by
    unfold r
    rw [exp_neg,exp_log (by linarith),inv_mul_cancel₀ (by linarith)]
  have h' : t * (∫ x, rowNorm v x * weight x) ≤ 2*r * (∫ x : E, weight x) := by
    change (∫ x, F x) = 2*m * (∫ x : E, weight x) at heF
    rw [heF,← mul_assoc (exp (-r)),eq,one_mul] at h
    linarith only [h]
  change mean (rowNorm v) ≤ B * √(2*r)
  apply le_of_mul_le_mul_left _ ht
  rw [show t * (B*√(2*r)) = 2*r by
    rw [← mul_assoc,show t*B = √(2*r) from div_mul_cancel₀ _ hb.ne',mul_self_sqrt (by positivity)]]
  unfold mean
  rw [← mul_div_assoc]
  exact (div_le_iff₀ mass_pos).mpr h'

end Papers.SingleIndex.Gaussian
