import Papers.LowRank.Oversampling

open Finset Module Submodule
namespace Papers.LowRank
noncomputable section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def compress (J : Submodule ℝ E) (x : Columns ι E) : Columns ι E :=
  fun i => (J.orthogonalProjection (x i) : E)

theorem spectral_cut (u : OrthonormalBasis ι ℝ E) (S : Finset ι) (s : ι → ℝ) :
    let x : Columns ι E := fun i => s i • u i
    ∃ J : Submodule ℝ E, finrank ℝ J = S.card ∧ compress J x = cut S x := by
  intro x
  let a : S → E := fun i => u i
  let J := span ℝ (Set.range a)
  have ind : LinearIndependent ℝ a := u.orthonormal.linearIndependent.comp
    (fun i : S => (i : ι)) Subtype.val_injective
  refine ⟨J, (finrank_span_eq_card ind).trans (Fintype.card_coe S), ?_⟩
  ext i
  change (J.orthogonalProjection (s i • u i) : E) = if i ∈ S then s i • u i else 0
  split_ifs with hi
  · exact orthogonalProjection_eq_self_iff.mpr
      (J.smul_mem _ (subset_span (Set.mem_range_self (⟨i,hi⟩ : S) (f := a))))
  · have h : J ≤ (ℝ ∙ u i)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_right.mpr
        (u.orthonormal.2 (show i ≠ (j : ι) from fun e => hi (e.symm ▸ j.property)))
    have ho : u i ∈ Jᗮ := fun _ hv => mem_orthogonal_singleton_iff_inner_left.mp (h hv)
    rw [map_smul, orthogonalProjection_eq_zero_iff.mpr ho,smul_zero,Submodule.coe_zero]

omit [DecidableEq ι] in
theorem residual_lower (u : OrthonormalBasis ι ℝ E) (s : ι → ℝ)
    (hs : ∀ i, 1 ≤ s i ^ 2) (K : Submodule ℝ E) (y : Columns ι E) (hy : ∀ i, y i ∈ K) :
    let x : Columns ι E := fun i => s i • u i
    (Fintype.card ι : ℝ) - finrank ℝ K ≤ ‖x-y‖^2 := by
  intro x
  rw [PiLp.norm_sq_eq_of_L2]
  have h := sum_le_sum (s := univ) fun i _ => head_loss K (u.orthonormal.1 i) (hy i) (hs i)
  rw [← mul_sum,one_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    weight_sum] at h
  exact h

/-- The diagonal family diag(a,1,...,1) and the rank-one comparator diag(d,0,...,0). -/
def spike (u : OrthonormalBasis (Fin 50) ℝ E) (a b : ℝ) : Columns (Fin 50) E :=
  fun i => (if i = 0 then a else b) • u i

omit [FiniteDimensional ℝ E] in
theorem spike_error (u : OrthonormalBasis (Fin 50) ℝ E) (a b d : ℝ) :
    ‖spike u a b-spike u d 0‖^2 = (a-d)^2 + 49*b^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have e (i : Fin 50) : ‖(spike u a b-spike u d 0) i‖^2 =
      b^2 + if i = 0 then (a-d)^2-b^2 else 0 := by
    by_cases hi : i = 0 <;>
      simp [spike,hi,← sub_smul,norm_smul,u.orthonormal.1]
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  ring

omit [FiniteDimensional ℝ E] in
theorem cut_error (u : OrthonormalBasis (Fin 50) ℝ E) (S : Finset (Fin 50))
    (h0 : 0 ∉ S) (hs : S.card = 25) (a d : ℝ) :
    ‖cut S (spike u a 1)-spike u d 0‖^2 = d^2 + 25 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have e (i : Fin 50) : ‖(cut S (spike u a 1)-spike u d 0) i‖^2 =
      (if i ∈ S then 1 else 0) + if i = 0 then d^2 else 0 := by
    by_cases hi : i = 0
    · simp [hi,cut,h0,spike,norm_smul,u.orthonormal.1]
    by_cases hm : i ∈ S <;> simp [hi,hm,cut,spike,u.orthonormal.1]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [← sum_filter,hs,add_comm]

omit [FiniteDimensional ℝ E] in
theorem cut_residual (u : OrthonormalBasis (Fin 50) ℝ E) (S : Finset (Fin 50))
    (h0 : 0 ∉ S) (hs : S.card = 25) :
    ‖spike u 5 1-cut S (spike u 5 1)‖^2 = 49 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have e (i : Fin 50) : ‖(spike u 5 1-cut S (spike u 5 1)) i‖^2 =
      (if i ∈ Sᶜ then 1 else 0) + if i = 0 then 24 else 0 := by
    by_cases hi : i = 0
    · norm_num [hi,cut,h0,spike,norm_smul,u.orthonormal.1]
    by_cases hm : i ∈ S <;> simp [hi,hm,cut,spike,u.orthonormal.1]
  simp_rw [e]
  rw [sum_add_distrib]
  rw [← sum_filter,show univ.filter (fun i => i ∈ Sᶜ) = Sᶜ by ext; simp, sum_const, card_compl]
  norm_num [card_compl,hs]

abbrev Plane50 := EuclideanSpace ℝ (Fin 50)

/-- Lemma 4 fails for Definition 2 alone at ε = 1/2. The residual comparison
holds against every rank-at-most-25 competitor. -/
theorem tail_only_counterexample :
    ∃ (x y : Columns (Fin 50) Plane50) (J : Submodule ℝ Plane50),
      finrank ℝ J = 25 ∧ finrank ℝ (span ℝ (Set.range (fun i => y i))) = 1 ∧
      (1 + 1 / (1 - (1:ℝ)/2)) * 1 < 25 ∧
      (∀ (K : Submodule ℝ Plane50) (z : Columns (Fin 50) Plane50),
        finrank ℝ K ≤ 25 → (∀ i, z i ∈ K) →
        ‖x-compress J x‖ ≤ (1+(1:ℝ)/2)*‖x-z‖) ∧
      (1+2*excess 25 1 (1-1/2))*‖x-y‖^2 < ‖compress J x-y‖^2 := by
  let u := EuclideanSpace.basisFun (Fin 50) ℝ
  let x := spike u 5 1
  let y := spike u 10 0
  let S := Ioi (24 : Fin 50)
  have hs : S.card = 25 := by decide
  have h0 : 0 ∉ S := by decide
  let s : Fin 50 → ℝ := fun i => if i = 0 then 5 else 1
  obtain ⟨J,hj,hcut⟩ := spectral_cut u S s
  change compress J x = cut S x at hcut
  refine ⟨x,y,J,hj.trans hs,?_,by norm_num,?_,?_⟩
  · have hr : span ℝ (Set.range (fun i => y i)) = ℝ ∙ y 0 := by
      apply le_antisymm
      · apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        by_cases hi : i = 0
        · subst i; exact mem_span_singleton_self _
        · simp [y,spike,hi]
      · exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨0,rfl⟩)
    rw [hr]
    apply finrank_span_singleton
    have hn := u.orthonormal.ne_zero (0 : Fin 50)
    simp [y,spike,hn]
  · intro K z hk hz
    have lower := residual_lower u s (by intro i; unfold s; split <;> norm_num) K z hz
    change (Fintype.card (Fin 50) : ℝ) - finrank ℝ K ≤ ‖x-z‖^2 at lower
    rw [Fintype.card_fin] at lower
    rw [hcut]
    apply le_of_sq_le_sq _ (by positivity)
    rw [show ‖x-cut S x‖^2 = 49 from cut_residual u S h0 hs, mul_pow]
    have hk' : (finrank ℝ K : ℝ) ≤ 25 := by exact_mod_cast hk
    push_cast at lower
    linarith
  · rw [hcut, show ‖x-y‖^2 = _ from spike_error u 5 1 10,
      show ‖cut S x-y‖^2 = _ from cut_error u S h0 hs 5 10]
    have h : 3 < Real.sqrt (1-1/2) * Real.sqrt (25-1) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have he : excess 25 1 (1-1/2) < 1/3 := by
      unfold excess
      rw [Real.sqrt_one, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

end
end Papers.LowRank
