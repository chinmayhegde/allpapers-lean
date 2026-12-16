import Papers.Ball

open scoped InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic test on a ball net suffices for the spectral norm. -/
theorem quadratic_net (A : E →L[ℝ] E)
    (symm : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    {T : Finset E} (inside : ∀ x ∈ T, ‖x‖ ≤ 1)
    (net : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ T, dist x y ≤ 1/8)
    {c : ℝ} (hc : 0 ≤ c) (ok : ∀ y ∈ T, |⟪A y,y⟫_ℝ| ≤ c) :
    ‖A‖ ≤ 4*c := by
  have near (x : E) (hx : ‖x‖ ≤ 1) : |⟪A x,x⟫_ℝ| ≤ c + ‖A‖/4 := by
    obtain ⟨y,hy,h⟩ := net x hx
    rw [dist_eq_norm] at h
    have b (v : E) (hv : ‖v‖ ≤ 1) : |⟪A (x-y),v⟫_ℝ| ≤ ‖A‖/8 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc
        _ ≤ ‖A (x-y)‖ * 1 := by gcongr
        _ ≤ ‖A‖ * (1/8) := by
          rw [mul_one]
          exact (A.le_opNorm _).trans (by gcongr)
        _ = _ := by ring
    have eq : ⟪A x,x⟫_ℝ = ⟪A y,y⟫_ℝ + ⟪A (x-y),x⟫_ℝ + ⟪A (x-y),y⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_left, symm y x, real_inner_comm (A x) y]
      ring
    rw [eq]
    have p := abs_add_le ⟪A y,y⟫_ℝ ⟪A (x-y),x⟫_ℝ
    exact (abs_add_le _ _).trans (by linarith [p,ok y hy,b x hx,b y (inside y hy)])
  have far (x : E) (hx : ‖x‖ ≤ 2) : |⟪A x,x⟫_ℝ| ≤ 4*c + ‖A‖ := by
    have h := near ((1/2:ℝ) • x) (by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith)
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
    linarith
  suffices ‖A‖ ≤ 2*c + ‖A‖/2 by linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  by_cases hz : A x = 0
  · rw [hz,norm_zero]; positivity
  let y := ‖A x‖⁻¹ • A x
  have hy : ‖y‖ = 1 := by simp [y,norm_smul,hz]
  have eq : ⟪A x,y⟫_ℝ = ‖A x‖ := by
    rw [show y = ‖A x‖⁻¹ • A x from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
      sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  have h := (abs_le.mp (far (x+y) (by linarith [norm_add_le x y]))).2
  have k := (abs_le.mp (far (x-y) (by linarith [norm_sub_le x y]))).1
  have he : ⟪A y,x⟫_ℝ = ‖A x‖ := by rw [symm y x,real_inner_comm,eq]
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,he,eq] at h k
  linarith

end
end Papers.LowRank
