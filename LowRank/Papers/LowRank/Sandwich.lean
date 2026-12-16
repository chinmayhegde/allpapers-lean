import Papers.LowRank.MatrixScores

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

theorem psd_criterion {A : Mat} (h : A.IsHermitian) :
    A.PosSemidef ↔ ∀ v : E, 0 ≤ ⟪A.toEuclideanLin v,v⟫_ℝ := by
  have e (v : E) : ⟪A.toEuclideanLin v,v⟫_ℝ = star (⇑v) ⬝ᵥ (A *ᵥ v) := by
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  simp_rw [e]
  exact ⟨fun p v => p.2 v,fun p => ⟨h,fun x => p ((EuclideanSpace.equiv V ℝ).symm x)⟩⟩

theorem scalar_action (c : ℝ) (x : E) :
    (c • (1 : Mat)).toEuclideanLin x = c • x := by
  ext i
  simp [toEuclideanLin_apply,smul_mulVec_assoc]

theorem norm_window {A : Mat} (h : A.IsHermitian) {d : ℝ} (b : ‖A‖ ≤ d) :
    Window A (-d) d := by
  have p (v : E) : |⟪A.toEuclideanLin v,v⟫_ℝ| ≤ d*‖v‖^2 := by
    rw [sq,← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((l2_opNorm_mulVec A v).trans (by gcongr)) (norm_nonneg _))
  constructor
  · apply (psd_criterion (h.sub (by simp [IsHermitian]))).mpr
    intro v
    rw [map_sub,LinearMap.sub_apply,scalar_action,inner_sub_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith [(abs_le.mp (p v)).1]
  · apply (psd_criterion (IsHermitian.sub (by simp [IsHermitian]) h)).mpr
    intro v
    rw [map_sub,LinearMap.sub_apply,scalar_action,inner_sub_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (abs_le.mp (p v)).2

theorem eigen_lower {A : Mat} (h : A.IsHermitian) {a : ℝ}
    (lo : (A-a • 1).PosSemidef) (i : V) : a ≤ h.eigenvalues i := by
  let x := h.eigenvectorBasis i
  have p := (psd_criterion lo.1).mp lo x
  have q : A.toEuclideanLin x = h.eigenvalues i • x := by
    ext j
    simpa [toEuclideanLin_apply,x] using congrFun (h.mulVec_eigenvectorBasis i) j
  have hx : ‖x‖ = 1 := h.eigenvectorBasis.orthonormal.1 i
  rw [map_sub,LinearMap.sub_apply,q,scalar_action,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hx] at p
  simpa using p

theorem inverse_norm {A : Mat} {a b : ℝ} (w : Window A a b) (ha : 0 < a) :
    ‖A⁻¹‖ ≤ 1/a := by
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  let y := A⁻¹.toEuclideanLin x
  change ‖y‖ ≤ 1/a
  have e : A.toEuclideanLin y = x := by
    ext i
    simp [y,toEuclideanLin_apply,mulVec_mulVec,
      mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (w.positive ha).det_pos.ne')]
  have p := (psd_criterion w.1.1).mp w.1 y
  rw [map_sub,LinearMap.sub_apply,e,scalar_action,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq] at p
  have q := real_inner_le_norm x y
  rw [hx] at q
  rw [le_div_iff₀ ha]
  nlinarith [norm_nonneg y]

theorem left_frob (A D : Mat) :
    ‖columns (A*D)‖ ≤ ‖A‖ * ‖columns D‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (columns D i)) _

omit [DecidableEq V] in
theorem adjoint_frob (A : Mat) : ‖columns Aᴴ‖ = ‖columns A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  simp [columns]

theorem score_smooth (C : Mat) {A B : Mat} {a b : ℝ} (ha : 0 < a)
    (x : Window A a b) (y : Window B a b) :
    ‖columns (precisionScore C A) - columns (precisionScore C B)‖ ≤
      1/a^2 * ‖columns A - columns B‖ := by
  have e : precisionScore C A - precisionScore C B = A⁻¹ * ((A-B) * B⁻¹) := by
    rw [sub_mul,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (y.positive ha).det_pos.ne'),
      mul_sub,← Matrix.mul_assoc,nonsing_inv_mul A
        (isUnit_iff_ne_zero.mpr (x.positive ha).det_pos.ne'),one_mul,mul_one]
    unfold precisionScore
    abel
  have r : ‖columns ((A-B) * B⁻¹)‖ ≤ (1/a)*‖columns (A-B)‖ := by
    rw [← adjoint_frob,conjTranspose_mul]
    refine (left_frob _ _).trans ?_
    rw [adjoint_frob,l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (inverse_norm y ha) (norm_nonneg _)
  rw [← map_sub,← map_sub,e]
  exact (left_frob _ _).trans ((mul_le_mul (inverse_norm x ha) r (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

end
end Papers.LowRank
