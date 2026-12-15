import Papers.Core

open scoped InnerProductSpace
namespace Papers.Generative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complete the square using the actual gradient step, with β the inverse step size. -/
theorem projection {x z u w g : E} {β ε : ℝ} (hb : 0 ≤ β)
    (step : β • (x-w) = g) (proj : ‖z-w‖^2 ≤ ‖u-w‖^2 + ε) :
    ⟪z-x,g⟫_ℝ + β/2*‖z-x‖^2 ≤ ⟪u-x,g⟫_ℝ + β/2*‖u-x‖^2 + β/2*ε := by
  rw [show z-w = z-x+(x-w) by abel,show u-w = u-x+(x-w) by abel,
      norm_add_sq_real,norm_add_sq_real] at proj
  rw [← step,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left proj hb]

theorem theorem2 (f : E → ℝ) {x z u w g gu : E} {α β ε γ Δ : ℝ}
    (ha : 0 < α) (hab : α ≤ β) (hg : ‖gu‖ ≤ γ) (diam : ‖x-u‖ ≤ Δ)
    (step : β • (x-w) = g) (proj : ‖z-w‖^2 ≤ ‖u-w‖^2 + ε)
    (rss : f z-f x ≤ ⟪z-x,g⟫_ℝ + β/2*‖z-x‖^2)
    (rsc : ⟪u-x,g⟫_ℝ + α/2*‖u-x‖^2 ≤ f u-f x)
    (rev : ⟪x-u,gu⟫_ℝ + α/2*‖x-u‖^2 ≤ f x-f u) :
    f z-f u ≤ (β/α-1)*(f x-f u+γ*Δ) + β/2*ε := by
  have geom : α/2*‖u-x‖^2 ≤ f x-f u+γ*Δ := by
    rw [norm_sub_rev]
    have t := mul_le_mul hg diam (norm_nonneg _) ((norm_nonneg _).trans hg)
    linarith only [rev,t,(abs_le.mp (abs_real_inner_le_norm (x-u) gu)).1]
  have one := projection (ha.le.trans hab) step proj
  rw [div_sub_one ha.ne',div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left geom (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left rss ha.le, mul_le_mul_of_nonneg_left rsc ha.le,
    mul_le_mul_of_nonneg_left one ha.le]

theorem pgd_path (f : E → ℝ) (x w g : ℕ → E) (u gu : E) {α β ε γ Δ : ℝ}
    (ha : 0 < α) (hab : α ≤ β) (hc : β < 2*α) (hg : ‖gu‖ ≤ γ)
    (diam : ∀ i, ‖x i-u‖ ≤ Δ)
    (step : ∀ i, β • (x i-w i) = g i)
    (proj : ∀ i, ‖x (i+1)-w i‖^2 ≤ ‖u-w i‖^2 + ε)
    (rss : ∀ i, f (x (i+1))-f (x i) ≤ ⟪x (i+1)-x i,g i⟫_ℝ + β/2*‖x (i+1)-x i‖^2)
    (rsc : ∀ i, ⟪u-x i,g i⟫_ℝ + α/2*‖u-x i‖^2 ≤ f u-f (x i))
    (rev : ∀ i, ⟪x i-u,gu⟫_ℝ + α/2*‖x i-u‖^2 ≤ f (x i)-f u) (n : ℕ) :
    let q := β/α-1
    f (x n)-f u ≤ q^n*(f (x 0)-f u) + (1-q^n)*((q*(γ*Δ)+β/2*ε)/(1-q)) := by
  have hq : 0 ≤ β/α-1 := sub_nonneg.mpr ((one_le_div ha).mpr hab)
  have hlt : β/α-1 < 1 := by rw [sub_lt_iff_lt_add,div_lt_iff₀ ha]; linarith
  apply iterate_bound (fun i => f (x i)-f u) _ _ hq _ n
  intro i
  rw [mul_div_cancel₀ _ (sub_pos.mpr hlt).ne']
  linarith only [theorem2 f ha hab hg (diam i) (step i) (proj i) (rss i) (rsc i) (rev i)]
end Papers.Generative
