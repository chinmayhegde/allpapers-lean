import Papers.LowRank.Failure

open scoped InnerProductSpace
open Module Finset
namespace Papers.LowRank
noncomputable section
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem compress_inner (J : Submodule ℝ E) (x y : Columns ι E) (hy : ∀ i, y i ∈ J) :
    ⟪compress J x,y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact sum_congr rfl fun i _ =>
    Submodule.inner_orthogonalProjection_eq_of_mem_right J (⟨y i,hy i⟩ : J) (x i)

/-- Definition 1 restricted to the joint space. -/
def Restricted (J : Submodule ℝ E) (F : Columns ι E → ℝ)
    (G : Columns ι E → Columns ι E) (m M : ℝ) : Prop :=
  ∀ a b, (∀ i, a i ∈ J) → (∀ i, b i ∈ J) →
    m/2*‖b-a‖^2 ≤ F b - F a - ⟪G a,b-a⟫_ℝ ∧
    F b - F a - ⟪G a,b-a⟫_ℝ ≤ M/2*‖b-a‖^2

/-- The extra test point stays inside J. No assertion of equivalence with
a lower bound on the operator norm of a Hessian is needed. -/
theorem restricted_gradient {J : Submodule ℝ E} {F : Columns ι E → ℝ}
    {G : Columns ι E → Columns ι E} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M)
    (h : Restricted J F G m M) (x y : Columns ι E)
    (hx : ∀ i, x i ∈ J) (hy : ∀ i, y i ∈ J) :
    let d := compress J (G x) - compress J (G y)
    m*‖x-y‖^2 ≤ ⟪x-y,d⟫_ℝ ∧ ‖d‖ ≤ M*‖x-y‖ := by
  intro d
  have hxy := h x y hx hy
  have hyx := h y x hy hx
  have he : ⟪x-y,d⟫_ℝ = ⟪G x,x-y⟫_ℝ - ⟪G y,x-y⟫_ℝ := by
    have hj : ∀ i, (x-y) i ∈ J := fun i => J.sub_mem (hx i) (hy i)
    unfold d
    rw [real_inner_comm,inner_sub_left,compress_inner _ _ _ hj,compress_inner _ _ _ hj]
  constructor
  · rw [he]
    rw [norm_sub_rev y x,← neg_sub x y,inner_neg_right] at hxy
    linarith only [hxy.1,hyx.1]
  let z := x - M⁻¹ • d
  have hd : ∀ i, d i ∈ J := fun i =>
    J.sub_mem (J.orthogonalProjection (G x i)).property (J.orthogonalProjection (G y i)).property
  have hz : ∀ i, z i ∈ J := fun i => J.sub_mem (hx i) (J.smul_mem _ (hd i))
  have h₁ := (h x z hx hz).2
  have h₂ := (show 0 ≤ m/2*‖z-y‖^2 by positivity).trans (h y z hy hz).1
  have h₃ : ⟪G x,d⟫_ℝ - ⟪G y,d⟫_ℝ = ‖d‖^2 := by
    rw [← compress_inner J _ _ hd, ← compress_inner J (G y) _ hd, ← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  rw [show z-x = -(M⁻¹ • d) by unfold z; abel, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), inner_neg_right,real_inner_smul_right] at h₁
  rw [show z-y = x-y-M⁻¹ • d by unfold z; abel,inner_sub_right,real_inner_smul_right] at h₂
  have h₄ := mul_le_mul_of_nonneg_left h₁ hM.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ hM.le
  rw [mul_sub, mul_neg, mul_inv_cancel_left₀ hM.ne',
    show M * (M / 2 * (M⁻¹ * ‖d‖) ^ 2) = ‖d‖^2 / 2 by field_simp; ring] at h₄
  rw [mul_sub, mul_sub M ⟪G y,x-y⟫_ℝ, mul_inv_cancel_left₀ hM.ne'] at h₅
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h₄, h₅, h₃, mul_le_mul_of_nonneg_left hyx.2 hM.le]

theorem nested_projection {K J : Submodule ℝ E} (h : K ≤ J) (x : E) :
    K.orthogonalProjection (J.orthogonalProjection x : E) = K.orthogonalProjection x := by
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.orthogonalProjection_eq_zero_iff, ← neg_sub]
  exact K.orthogonal.neg_mem fun _ hv =>
    Submodule.inner_right_of_mem_orthogonal (h hv)
      (Submodule.sub_orthogonalProjection_mem_orthogonal x)

def col (a : Columns ι E) := Submodule.span ℝ (Set.range (fun i => a i))

omit [FiniteDimensional ℝ E] in
theorem col_mem (a : Columns ι E) (i : ι) : a i ∈ col a :=
  Submodule.subset_span ⟨i,rfl⟩

def joint (x z y : Columns ι E) := col x ⊔ col z ⊔ col y

theorem joint_dim (x z y : Columns ι E) {r : ℕ} (hx : finrank ℝ (col x) ≤ r)
    (hz : finrank ℝ (col z) ≤ r) :
    finrank ℝ (joint x z y) ≤ 2*r + finrank ℝ (col y) := by
  have a := Submodule.finrank_add_le_finrank_add_finrank (col x) (col z)
  have b := Submodule.finrank_add_le_finrank_add_finrank (col x ⊔ col z) (col y)
  unfold joint
  omega

variable [DecidableEq ι]

theorem cut_rank (S : Finset ι) (x : Columns ι E) : finrank ℝ (col (cut S x)) ≤ S.card := by
  let a : S → E := fun i => x i
  have h : col (cut S x) ≤ Submodule.span ℝ (Set.range a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ S
    · change cut S x i ∈ Submodule.span ℝ (Set.range a)
      rw [show cut S x i = a ⟨i,hi⟩ by simp [cut,hi,a]]
      exact Submodule.subset_span (Set.mem_range_self (f := a) ⟨i,hi⟩)
    · simp [cut,hi]
  exact (Submodule.finrank_mono h).trans
    ((finrank_range_le_card a).trans_eq (Fintype.card_coe S))

theorem sqrt_upper (a : ℝ) : a ≤ Real.sqrt a ^ 2 := by
  rcases le_total a 0 with h | h
  · exact h.trans (sq_nonneg _)
  · exact (Real.sq_sqrt h).symm.le

/-- Theorem 9 at b=1, and an aligned spectral version of Theorem 5 at b=1-ε.
The second disjunct allows discarding negative modes against a PSD target. -/
theorem spectral_step (u : OrthonormalBasis ι ℝ E) (S : Finset ι) (s : ι → ℝ)
    (x y : Columns ι E) (F : Columns ι E → ℝ) (G : Columns ι E → Columns ι E)
    {b t m M η : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hm : 0 ≤ m) (hM : 0 < M)
    (hη : 0 ≤ η) (hx : finrank ℝ (col x) ≤ S.card) (hr : finrank ℝ (col y) < S.card)
    (ratio : b = 1 ∨ (finrank ℝ (col y) : ℝ) ≤ b*(S.card-finrank ℝ (col y)))
    (curv : ∀ J : Submodule ℝ E, finrank ℝ J ≤ 2*S.card + finrank ℝ (col y) →
      Restricted J F G m M)
    (svd : ∀ i, (x-η • G x) i = s i • u i ∨
      (s i = 0 ∧ ⟪(x-η • G x) i,y i⟫_ℝ ≤ 0))
    (keep : ∀ i ∈ S, b*t ≤ s i ^ 2) (drop : ∀ i ∈ Sᶜ, s i ^ 2 ≤ t) :
    let z := cut S (fun i => s i • u i)
    let ν := Real.sqrt (1+2*excess S.card (finrank ℝ (col y)) b)
    ‖z-y‖ ≤ ν * Real.sqrt (1+M^2*η^2-2*m*η)*‖x-y‖ +
      ν*η*‖compress (joint x z y) (G y)‖ := by
  intro z ν
  let J := joint x z y
  have hj : col y ≤ J := le_sup_right
  have jx : col x ≤ J := le_sup_left.trans le_sup_left
  have jz : col z ≤ J := le_sup_right.trans le_sup_left
  have hxx := fun i => jx (col_mem x i)
  have hyy := fun i => hj (col_mem y i)
  have hg := restricted_gradient hm hM (curv J (joint_dim x z y hx (cut_rank S _))) x y hxx hyy
  refine maple hη (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (sqrt_upper _)
    hg.1 hg.2 ?_
  let v := x-η • compress J (G x)
  have hp (i) : v i = (J.orthogonalProjection ((x-η • G x) i) : E) := by
    change x i - η • (J.orthogonalProjection (G x i) : E) =
      (J.orthogonalProjection (x i-η • G x i) : E)
    rw [map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      Submodule.orthogonalProjection_eq_self_iff.mpr (hxx i)]
  let w : Columns ι E := fun i => (J.orthogonalProjection (s i • u i) : E)
  have dist : ‖w-y‖ ≤ ‖v-y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply sum_le_sum
    intro i _
    change ‖(J.orthogonalProjection (s i • u i) : E)-y i‖^2 ≤ ‖v i-y i‖^2
    rw [hp]
    rcases svd i with h|⟨hs,h⟩
    · rw [h]
    rw [hs,zero_smul,map_zero,Submodule.coe_zero,zero_sub,norm_neg,norm_sub_sq_real]
    have he : ⟪(J.orthogonalProjection ((x-η • G x) i) : E),y i⟫_ℝ =
        ⟪(x-η • G x) i,y i⟫_ℝ :=
      Submodule.inner_orthogonalProjection_eq_of_mem_right J (⟨y i,hyy i⟩ : J) _
    rw [he]
    linarith [sq_nonneg ‖(J.orthogonalProjection ((x-η • G x) i) : E)‖]
  have eq (i) (hi : i ∈ S) : w i = s i • u i := by
    apply Submodule.orthogonalProjection_eq_self_iff.mpr
    apply jz
    simpa [z,cut,hi] using col_mem z i
  have hcut : z = cut S w := by
    ext i
    by_cases hi : i ∈ S <;> simp [z,cut,hi,eq i]
  have ha := spectral_bound (col y) u S s w y (col_mem y) ht hb hr ratio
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
