import Papers.LowRank.Truncation

open Finset Module
namespace Papers.LowRank
noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def cut (S : Finset ι) (x : Columns ι E) : Columns ι E :=
  fun i => if i ∈ S then x i else 0

theorem pay_tail {k r w H t b c : ℝ} (hw : 0 ≤ w) (hwk : w ≤ k)
    (ht : 0 ≤ t) (hc : c ≤ 1 + 2*c^2*b)
    (scale : c^2*b*(r-k) = k) (head : b*t*(r-k+w) ≤ H) :
    (c+1)*t*w ≤ 2*c^2*H := by
  calc
    _ ≤ (2+2*c^2*b)*t*w := by
      gcongr ?_ * t * w
      linarith
    _ ≤ 2*t*k + 2*c^2*b*t*w := by linarith only [mul_le_mul_of_nonneg_left hwk ht]
    _ = 2*c^2*(b*t*(r-k+w)) := by linarith only [congrArg (fun a : ℝ => 2*t*a) scale]
    _ ≤ _ := mul_le_mul_of_nonneg_left head (by positivity)

/-- A spectral selection may miss some large singular values. We require an
explicit comparison between the selected and omitted squared singular values.
The input x may already be compressed onto the joint column space. -/
theorem oversampled (K : Submodule ℝ E) (u : OrthonormalBasis ι ℝ E)
    (S : Finset ι) (s : ι → ℝ) (x y : Columns ι E) (hy : ∀ i, y i ∈ K)
    {b t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hcost : c ≤ 1+2*c^2*b)
    (scale : c^2*b*((S.card : ℝ)-finrank ℝ K) = finrank ℝ K)
    (keep : ∀ i ∈ S, x i = s i • u i ∧ b*t ≤ s i ^ 2)
    (drop : ∀ i ∈ Sᶜ, K.orthogonalProjection (x i) = s i • K.orthogonalProjection (u i) ∧
      s i ^ 2 ≤ t) :
    ‖cut S x-y‖^2 ≤ (1+2*c)*‖x-y‖^2 := by
  let w := fun i => weight K (u i)
  let d := fun i => ‖x i-y i‖^2
  have hw (i) : 0 ≤ w i := sq_nonneg _
  have total : ∑ i ∈ S, w i + ∑ i ∈ Sᶜ, w i = (finrank ℝ K : ℝ) := by
    rw [sum_add_sum_compl]; exact weight_sum K u
  have hhead : b*t*((S.card : ℝ)-finrank ℝ K + ∑ i ∈ Sᶜ, w i) ≤ ∑ i ∈ S, d i := by
    have h := sum_le_sum (s := S) fun i hi =>
      head_loss K (u.orthonormal.1 i) (hy i) (keep i hi).2
    simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
    have he : ((S.card : ℝ)-finrank ℝ K + ∑ i ∈ Sᶜ, w i) =
        S.card - ∑ i ∈ S, w i := by linarith
    rw [he]
    refine h.trans_eq (sum_congr rfl fun i hi => ?_)
    unfold d
    rw [(keep i hi).1]
  have cost := pay_tail (sum_nonneg (s := Sᶜ) fun i _ => hw i)
    (show ∑ i ∈ Sᶜ, w i ≤ (finrank ℝ K : ℝ) by
      linarith only [total, sum_nonneg (s := S) fun i _ => hw i]) ht hcost scale hhead
  have htail : ∑ i ∈ Sᶜ, c*(‖y i‖^2 - d i) ≤
      ∑ i ∈ Sᶜ, (c^2*d i + (c+1)*t*w i) :=
    sum_le_sum fun i hi => tail_loss K (hy i) hc.le (drop i hi).2 (drop i hi).1
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at htail
  have he : ‖cut S x-y‖^2 = ∑ i ∈ S, d i + ∑ i ∈ Sᶜ, ‖y i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← sum_add_sum_compl S]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [cut,hi,d]
    · exact sum_congr rfl fun i hi => by simp [cut,mem_compl.mp hi]
  have hd : ‖x-y‖^2 = ∑ i ∈ S, d i + ∑ i ∈ Sᶜ, d i := by
    rw [sum_add_sum_compl,PiLp.norm_sq_eq_of_L2]; rfl
  rw [he,hd]
  apply le_of_mul_le_mul_left _ hc
  linarith only [htail,cost,mul_nonneg (sq_nonneg c)
    (sum_nonneg (s := Sᶜ) fun i _ => show 0 ≤ d i from sq_nonneg _)]

def excess (r k b : ℝ) := Real.sqrt k / (Real.sqrt b * Real.sqrt (r-k))

theorem spectral_bound (K : Submodule ℝ E) (u : OrthonormalBasis ι ℝ E)
    (S : Finset ι) (s : ι → ℝ) (x y : Columns ι E) (hy : ∀ i, y i ∈ K)
    {b t : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hr : finrank ℝ K < S.card)
    (ratio : b = 1 ∨ (finrank ℝ K : ℝ) ≤ b*(S.card-finrank ℝ K))
    (keep : ∀ i ∈ S, x i = s i • u i ∧ b*t ≤ s i ^ 2)
    (drop : ∀ i ∈ Sᶜ, K.orthogonalProjection (x i) = s i • K.orthogonalProjection (u i) ∧
      s i ^ 2 ≤ t) :
    ‖cut S x-y‖^2 ≤ (1+2*excess S.card (finrank ℝ K) b)*‖x-y‖^2 := by
  by_cases hk : finrank ℝ K = 0
  · have hz : y = 0 := by
      ext i
      exact congrArg Subtype.val ((finrank_zero_iff_forall_zero.mp hk) (⟨y i,hy i⟩ : K))
    simp only [hz, sub_zero, hk, Nat.cast_zero, excess, Real.sqrt_zero, zero_div, mul_zero,
      add_zero, one_mul, PiLp.norm_sq_eq_of_L2]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · simp [cut,hi]
    · simp [cut,hi]
  have hk' : 0 < (finrank ℝ K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hd : 0 < (S.card : ℝ)-finrank ℝ K := sub_pos.mpr (by exact_mod_cast hr)
  let c := excess S.card (finrank ℝ K) b
  have hc : 0 < c := by unfold c excess; positivity
  have hs : c^2*b*((S.card : ℝ)-finrank ℝ K) = finrank ℝ K := by
    unfold c excess
    rw [div_pow, mul_pow, Real.sq_sqrt hk'.le, Real.sq_sqrt hb.le, Real.sq_sqrt hd.le]
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
  refine oversampled K u S s x y hy ht hc ?_ hs keep drop
  rcases ratio with rfl | h
  · nlinarith [sq_nonneg (c-1)]
  · have hle : c^2 ≤ 1 := by
      apply le_of_mul_le_mul_right _ (mul_pos hb hd)
      rw [← mul_assoc,hs,one_mul]
      exact h
    nlinarith [mul_nonneg (sq_nonneg c) hb.le]

/-- Lemma 15, equation (17). In right singular coordinates the columns are
sᵢ uᵢ. The target is arbitrary in a k-dimensional column space. -/
theorem exact_truncation (K : Submodule ℝ E) (u : OrthonormalBasis ι ℝ E)
    (S : Finset ι) (s : ι → ℝ) (y : Columns ι E) (hy : ∀ i, y i ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (hr : finrank ℝ K < S.card)
    (keep : ∀ i ∈ S, t ≤ s i ^ 2) (drop : ∀ i ∈ Sᶜ, s i ^ 2 ≤ t) :
    let x : Columns ι E := fun i => s i • u i
    ‖cut S x-y‖^2 ≤ (1+2*Real.sqrt (finrank ℝ K) /
      Real.sqrt ((S.card : ℝ)-finrank ℝ K))*‖x-y‖^2 := by
  intro x
  simpa only [excess,Real.sqrt_one,one_mul,mul_div_assoc] using
    spectral_bound K u S s x y hy ht zero_lt_one hr (.inl rfl)
      (fun i hi => ⟨rfl, by simpa using keep i hi⟩)
      (fun i hi => ⟨map_smul _ _ _,drop i hi⟩)

end
end Papers.LowRank
