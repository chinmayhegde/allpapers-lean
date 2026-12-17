import Papers.Subspaces.Recovery

open scoped InnerProductSpace
open Real
namespace Papers.Subspaces
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J I : Type} [Fintype J] [Fintype I]

abbrev Columns (J : Type) (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : J => E)

def colSpace (J : Type) [Fintype J] (U : Submodule ℝ E) : Submodule ℝ (Columns J E) where
  carrier := {x | ∀ j, x j ∈ U}
  add_mem' := fun hx hy j => U.add_mem (hx j) (hy j)
  zero_mem' := fun _ => U.zero_mem
  smul_mem' := fun c _ hx j => U.smul_mem c (hx j)

theorem column_projection (A : Columns J E) (U : Submodule ℝ E) (j : J) :
    P (colSpace J U) A j = P U (A j) := by
  let Y : Columns J E := (WithLp.equiv 2 (J → E)).symm fun i => P U (A i)
  have e : P (colSpace J U) A = Y := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    · exact fun i => (U.orthogonalProjection (A i)).property
    intro w hw
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero (fun i _ =>
      U.orthogonalProjection_inner_eq_zero (A i) (w i) (hw i))
  rw [e]
  rfl

def rayleigh (A : Columns J E) (z : E) := ∑ j, ⟪z,A j⟫_ℝ ^ 2

theorem captured_energy (A : Columns J E) {U : Submodule ℝ E} (Z : OrthonormalBasis I ℝ U) :
    ‖P (colSpace J U) A‖^2 = ∑ i, rayleigh A (Z i) := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold rayleigh
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  apply Finset.sum_congr rfl
  intro j _
  rw [column_projection]
  change ‖U.orthogonalProjection (A j)‖^2 = _
  rw [← Z.sum_sq_norm_inner]
  simp only [Submodule.inner_orthogonalProjection_eq_of_mem_left,Real.norm_eq_abs,sq_abs]

/-- The deterministic implication on the joint success event of Fact 11.
s and t stand for the squared leading and next singular values. -/
theorem svd_transfer (A : Columns J E) {U : Submodule ℝ E} (Z : OrthonormalBasis I ℝ U)
    {s : I → ℝ} {t ε : ℝ} (he : 0 ≤ ε) (hs : ∀ i, t ≤ s i)
    (approx : ∀ i, |rayleigh A (Z i) - s i| ≤ ε*t)
    (V : Submodule ℝ (Columns J E)) (opt : ‖P V A‖^2 ≤ ∑ i, s i)
    (tail : ‖A-P (colSpace J U) A‖ ≤ (1+ε)*√(‖A‖^2 - ∑ i, s i)) :
    (1-ε)*‖P V A‖ ≤ ‖P (colSpace J U) A‖ ∧
    ‖A-P (colSpace J U) A‖ ≤ (1+ε)*‖A-P V A‖ := by
  have best : √(‖A‖^2 - ∑ i, s i) ≤ ‖A-P V A‖ :=
    sqrt_le_iff.mpr ⟨norm_nonneg _,by linarith only [opt,energy V A]⟩
  refine ⟨?_,tail.trans (mul_le_mul_of_nonneg_left best (by positivity))⟩
  by_cases h : 1 ≤ ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (norm_nonneg _)).trans
      (norm_nonneg _)
  have hp : 0 ≤ 1-ε := by linarith
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,captured_energy A Z]
  calc
    _ ≤ (1-ε)*‖P V A‖^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ ≤ (1-ε)*∑ i, s i := mul_le_mul_of_nonneg_left opt hp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        linarith only [(abs_le.mp (approx i)).1,mul_le_mul_of_nonneg_left (hs i) he])

theorem printed_rate : (168:ℝ)/100 < contraction (9/10) (11/10) (1/10) := by
  have h : 7/10 < loss (9/10) (1/10) := by
    rw [loss,capture,Real.lt_sqrt (by norm_num)]
    norm_num
  unfold contraction
  linarith

theorem tighter_rate {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/50) :
    0 ≤ capture (99/100) δ ∧ capture (99/100) δ < 1 ∧
      contraction (99/100) (11/10) δ < 9/10 := by
  have ha : 19/20 ≤ capture (99/100) δ := by unfold capture; linarith
  have h : loss (99/100) δ ≤ 1/3 := sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  refine ⟨by linarith,by unfold capture; linarith,?_⟩
  unfold contraction
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem application {M N : Model E} {A : E →ₗ[ℝ] F} {H T : E → Submodule ℝ E}
    {δ : ℝ} {x : E} (hx : Fits M x) (e : F) (he : 0 < ‖e‖)
    (hh : Head (together M M) N (99/100) H) (ht : Tail M M (11/10) T)
    (rip : ModelRIP A (together (together M M) N) δ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/50) :
    let r := contraction (99/100) (11/10) δ
    r < 9/10 ∧ ‖x-iterate A (A x+e) H T (rounds ‖x‖ ‖e‖ r + 1)‖ ≤
      (1+amplification (99/100) (11/10) δ/(1-r))*‖e‖ := by
  obtain ⟨ha,hb,hr⟩ := tighter_rate hd hu
  exact ⟨hr,recovery hx e he hh ht rip hd (by norm_num) (by norm_num) ha hb
    (hr.trans (by norm_num))⟩

end
end Papers.Subspaces
