import Papers.Subspaces.Histogram

namespace Papers.Subspaces.Grid

noncomputable def quota (A τ : ℝ) := ⌊2*A/τ⌋₊

theorem rounded {A τ : ℝ} (ha : 1 ≤ A) (ht : 0 < τ) (hu : τ < 1) :
    0 < quota A τ ∧ (quota A τ : ℝ) ≤ 2*A/τ ∧
    (1-τ)*(2*A) ≤ (quota A τ : ℝ)*τ := by
  have h := Nat.lt_floor_add_one (2*A/τ)
  rw [div_lt_iff₀ ht] at h
  have l : 1 ≤ 2*A/τ := by rw [le_div_iff₀ ht]; linarith
  refine ⟨Nat.floor_pos.mpr l, Nat.floor_le (by linarith),?_⟩
  unfold quota
  nlinarith

theorem dense_side {A τ H m h l : ℝ} (ha : 1 ≤ A) (ht : 0 < τ) (hu : τ < 1)
    (hH : 0 ≤ H) (big : 2*A/τ < m) (price : τ*H/2 ≤ l*A)
    (oracle : H-l*A ≤ h-l*m) :
    (1-τ)*H ≤ (quota A τ : ℝ)/(m+quota A τ)*h := by
  let s : ℝ := quota A τ
  have a : 0 < A := by linarith
  have ma : A < m := by
    apply lt_trans _ big
    rw [lt_div_iff₀ ht]
    nlinarith
  have hm := a.trans ma
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have c : (1-τ)*(2*A) ≤ s*τ := (rounded ha ht hu).2.2
  have lower : (1-τ)*H ≤ s*l := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
    linarith only [mul_le_mul_of_nonneg_right c hH, mul_le_mul_of_nonneg_left price hs]
  change (1-τ)*H ≤ s/(m+s)*h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have d : (1-τ)*H*(m-A) ≤ s*l*(m-A) :=
    mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr ma.le)
  have r : (1-τ)*A ≤ τ*s := by linarith [mul_nonneg (sub_nonneg.mpr hu.le) a.le]
  linarith only [d,mul_le_mul_of_nonneg_right r hH,mul_le_mul_of_nonneg_left oracle hs]

theorem sparse_side {A τ H l u h m : ℝ} (hl : 0 ≤ l) (hu : l ≤ u)
    (hm : 0 ≤ m) (low : l*A ≤ τ*H/2) (width : (u-l)*A ≤ τ*H/2)
    (oracle : H-u*A ≤ h-u*m) : (1-τ)*H ≤ h := by
  linarith [mul_nonneg (hl.trans hu) hm]

end Papers.Subspaces.Grid
