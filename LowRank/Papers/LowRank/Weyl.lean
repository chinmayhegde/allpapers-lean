import Papers.LowRank.Truncation

open scoped InnerProductSpace
open Finset Module Submodule
namespace Papers.LowRank
noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Full ordered singular coordinates. Zero singular values and ties are allowed. -/
structure SingularSystem (A : E →L[ℝ] E) (s : Fin n → ℝ) where
  left : OrthonormalBasis (Fin n) ℝ E
  right : OrthonormalBasis (Fin n) ℝ E
  action : ∀ i, A (right i) = s i • left i
  sorted : Antitone s
  nonneg : ∀ i, 0 ≤ s i

def directions (u : OrthonormalBasis (Fin n) ℝ E) (S : Finset (Fin n)) :=
  span ℝ (Set.range (fun i : S => u i))

theorem directions_dim (u : OrthonormalBasis (Fin n) ℝ E) (S : Finset (Fin n)) :
    finrank ℝ (directions u S) = S.card :=
  (finrank_span_eq_card (u.orthonormal.linearIndependent.comp
    (fun i : S => (i : Fin n)) Subtype.val_injective)).trans (Fintype.card_coe S)

theorem outside_zero (u : OrthonormalBasis (Fin n) ℝ E) (S : Finset (Fin n))
    {x : E} (hx : x ∈ directions u S) {i : Fin n} (hi : i ∉ S) :
    ⟪u i,x⟫_ℝ = 0 := by
  have h : directions u S ≤ (ℝ ∙ u i)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr
      (u.orthonormal.2 (show i ≠ (j : Fin n) from fun e => hi (e.symm ▸ j.property)))
  exact mem_orthogonal_singleton_iff_inner_right.mp (h hx)

variable {A C : E →L[ℝ] E} {s t : Fin n → ℝ}

theorem singular_energy (a : SingularSystem A s) (x : E) :
    ‖A x‖^2 = ∑ i, s i ^ 2 * ‖⟪a.right i,x⟫_ℝ‖^2 := by
  have he : A x = ∑ i, (s i * ⟪a.right i,x⟫_ℝ) • a.left i := by
    calc
      _ = A (∑ i, ⟪a.right i,x⟫_ℝ • a.right i) := congrArg A (a.right.sum_repr' x).symm
      _ = _ := by simp_rw [map_sum,map_smul,a.action,smul_smul,mul_comm]
  rw [← a.left.sum_sq_norm_inner,he]
  refine sum_congr rfl fun i _ => ?_
  rw [a.left.orthonormal.inner_right_fintype, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem large_space (a : SingularSystem A s) (i : Fin n) {x : E}
    (hx : x ∈ directions a.right (Iic i)) : s i * ‖x‖ ≤ ‖A x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← a.right.sum_sq_norm_inner x, mul_sum, singular_energy a]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Iic i
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (a.nonneg i) (a.sorted (mem_Iic.mp hj)) 2) (sq_nonneg _)
  · simp [outside_zero _ _ hx hj]

theorem small_space (a : SingularSystem A s) (i : Fin n) {x : E}
    (hx : x ∈ directions a.right (Ici i)) : ‖A x‖ ≤ s i * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (a.nonneg i) (norm_nonneg _))
  rw [mul_pow, ← a.right.sum_sq_norm_inner x, mul_sum, singular_energy a]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Ici i
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (a.nonneg j) (a.sorted (mem_Ici.mp hj)) 2) (sq_nonneg _)
  · simp [outside_zero _ _ hx hj]

variable [FiniteDimensional ℝ E]

theorem weyl_one_side (a : SingularSystem A s) (c : SingularSystem C t) (i : Fin n) :
    s i ≤ t i + ‖A-C‖ := by
  by_contra! h
  have hd : Disjoint (directions a.right (Iic i)) (directions c.right (Ici i)) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    by_contra hn
    have ha := large_space a i hx
    have hb := small_space c i hy
    have he := norm_sub_le (A x-C x) (-(C x))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at he
    have hg : ‖A x-C x‖ ≤ ‖A-C‖*‖x‖ := (A-C).le_opNorm x
    linarith only [ha,hb,he,hg,mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)]
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [directions_dim,directions_dim,Fin.card_Iic,Fin.card_Ici,
    Module.finrank_eq_card_basis a.right.toBasis,Fintype.card_fin] at hdim
  omega

/-- Lemma 18, pointwise form of the maximum bound. -/
theorem weyl (B : E →L[ℝ] E) (a : SingularSystem A s) (c : SingularSystem (A+B) t)
    (i : Fin n) : |t i - s i| ≤ ‖B‖ := by
  have h := weyl_one_side c a i
  have g := weyl_one_side a c i
  rw [add_sub_cancel_left] at h
  rw [norm_sub_rev,add_sub_cancel_left] at g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Papers.LowRank
