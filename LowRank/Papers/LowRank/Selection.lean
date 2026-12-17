import Papers.LowRank.Rotate

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

/-- The selected right basis may depend on the current data and step.
A clipped negative direction needs a nonpositive pairing with the target. -/
theorem selection_tail (C B X Z U R : Mat) (orth : R * Rᴴ = 1)
    (u : OrthonormalBasis V ℝ E) (S : Finset V) (s : V → ℝ)
    {b t η : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hr : dim U < S.card)
    (ratio : b = 1 ∨ (dim U : ℝ) ≤ b*(S.card-dim U))
    (svd : ∀ i, columns ((X-η • precisionScore C (B+X))*R) i = s i • u i ∨
      (s i = 0 ∧ ⟪columns ((X-η • precisionScore C (B+X))*R) i,columns (U*R) i⟫_ℝ ≤ 0))
    (output : columns (Z*R) = cut S (fun i => s i • u i))
    (keep : ∀ i ∈ S, b*t ≤ s i ^ 2) (drop : ∀ i ∈ Sᶜ, s i ^ 2 ≤ t) :
    TailStep C B X Z U η (Real.sqrt (1+2*excess S.card (dim U) b)) := by
  let J := joint (columns X) (columns Z) (columns U)
  have hj : col (columns U) ≤ J := le_sup_right
  have jx : col (columns X) ≤ J := le_sup_left.trans le_sup_left
  have jz : col (columns Z) ≤ J := le_sup_right.trans le_sup_left
  let ν := Real.sqrt (1+2*excess S.card (dim U) b)
  let v := rotate R (columns X-η • localScore C B X Z U X)
  let y := rotate R (columns U)
  let z := rotate R (columns Z)
  rw [← rotate_columns] at output
  have hyy := fun i => hj (rotate_mem R (columns U) i)
  have e : v = compress J (columns ((X-η • precisionScore C (B+X))*R)) := by
    have q : columns X-η • localScore C B X Z U X =
        compress J (columns (X-η • precisionScore C (B+X))) := by
      rw [map_sub,map_smul]
      apply PiLp.ext
      intro i
      change columns X i - η • (J.orthogonalProjection (columns (precisionScore C (B+X)) i) : E) =
        (J.orthogonalProjection (columns X i-η • columns (precisionScore C (B+X)) i) : E)
      rw [map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,
        Submodule.orthogonalProjection_eq_self_iff.mpr (jx (col_mem _ i))]
    unfold v
    rw [q,rotate_project,rotate_columns]
  have hp (i) : v i = (J.orthogonalProjection
      (columns ((X-η • precisionScore C (B+X))*R) i) : E) := by rw [e]; rfl
  simp_rw [← rotate_columns R U] at svd
  unfold TailStep
  rw [← rotate_norm orth (columns Z-columns U),
    ← rotate_norm orth (columns X-η • localScore C B X Z U X-columns U), map_sub,
    map_sub (rotate R) (columns X-η • localScore C B X Z U X)]
  change ‖z-y‖ ≤ ν * ‖v-y‖
  let w : Columns V E := fun i => (J.orthogonalProjection (s i • u i) : E)
  have dist : ‖w-y‖ ≤ ‖v-y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    change ‖(J.orthogonalProjection (s i • u i) : E)-y i‖^2 ≤ ‖v i-y i‖^2
    rw [hp]
    rcases svd i with h|⟨hs,h⟩
    · rw [h]
    rw [hs,zero_smul,map_zero,Submodule.coe_zero,zero_sub,norm_neg,norm_sub_sq_real]
    have he : ⟪(J.orthogonalProjection (columns ((X-η • precisionScore C (B+X))*R) i) : E),y i⟫_ℝ =
        ⟪columns ((X-η • precisionScore C (B+X))*R) i,y i⟫_ℝ :=
      Submodule.inner_orthogonalProjection_eq_of_mem_right J (⟨y i,hyy i⟩ : J) _
    rw [he]
    change ⟪columns ((X-η • precisionScore C (B+X))*R) i,y i⟫_ℝ ≤ 0 at h
    linarith [sq_nonneg ‖(J.orthogonalProjection (columns ((X-η • precisionScore C (B+X))*R) i) : E)‖]
  have eq (i) (hi : i ∈ S) : w i = s i • u i := by
    apply Submodule.orthogonalProjection_eq_self_iff.mpr
    apply jz
    simpa only [output,cut,if_pos hi] using rotate_mem R (columns Z) i
  have hcut : z = cut S w := by
    ext i
    by_cases hi : i ∈ S <;> simp [z,output,cut,hi,eq i]
  have ha := spectral_bound (col (columns U)) u S s w y (rotate_mem R (columns U)) ht hb hr ratio
    (fun i hi => ⟨eq i hi,keep i hi⟩)
    (fun i hi => ⟨by unfold w; rw [nested_projection hj,map_smul],drop i hi⟩)
  have hnorm : ‖z-y‖ ≤ ν*‖w-y‖ := by
    rw [hcut]
    apply le_of_sq_le_sq _ (by unfold ν; positivity)
    rw [mul_pow]
    exact ha.trans (mul_le_mul_of_nonneg_right (sqrt_upper _) (sq_nonneg _))
  exact hnorm.trans (mul_le_mul_of_nonneg_left dist (Real.sqrt_nonneg _))

end
end Papers.LowRank
