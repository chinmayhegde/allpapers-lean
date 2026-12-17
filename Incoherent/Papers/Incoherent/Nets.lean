import Papers.Incoherent.Random

open Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Papers.Incoherent

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S T : Set E} {δ ε K r : ℝ} {L R : Finset E}

/-- Cover the bounded part of each component's secant cone. -/
def ConeCover (S : Set E) (ε r : ℝ) (L : Finset E) :=
  ∀ a ∈ S, ∀ u ∈ S, ∀ t : ℝ, 0 ≤ t → (1-ε)*‖t • (a-u)‖^2 ≤ 1 →
    ∃ y ∈ L, ‖t • (a-u)-y‖ ≤ r

theorem normalize_near {w z : E} (hw : ‖w‖ = 1) (hz : z ≠ 0) :
    ‖w - ‖z‖⁻¹ • z‖ ≤ 2*‖w-z‖ := by
  have hp := norm_pos_iff.mpr hz
  have d : ‖z - ‖z‖⁻¹ • z‖ ≤ ‖w-z‖ := by
    rw [show z - ‖z‖⁻¹ • z = (1-‖z‖⁻¹) • z by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,show |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖-1| by
        conv_lhs => rhs; rw [← abs_of_nonneg (norm_nonneg z)]
        rw [← abs_mul,sub_mul,one_mul,inv_mul_cancel₀ hp.ne']]
    have b := abs_norm_sub_norm_le w z
    rw [hw,abs_sub_comm] at b
    exact b
  have h := dist_triangle w z (‖z‖⁻¹ • z)
  simp only [dist_eq_norm] at h
  linarith only [h,d]

theorem combine (h : Apart S T ε) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : ConeCover S ε r L) (hr : ConeCover T ε r R) (small : 2*r < 1) :
    ∃ net : Finset E, net.card ≤ L.card * R.card ∧ Mesh S T net (4*r) := by
  classical
  let Z := ((L ×ˢ R).image (fun p => p.1+p.2)).erase 0
  refine ⟨Z.image (fun z => ‖z‖⁻¹ • z),card_image_le.trans ?_,?_,?_⟩
  · exact card_erase_le.trans (card_image_le.trans (by rw [card_product]))
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    simp [norm_smul,(mem_erase.mp hz).1]
  intro a ha u hu b hb v hv
  let x := (a-u)+(b-v)
  dsimp only
  intro hx
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have pn : 0 < ‖x‖⁻¹ := by positivity
  have d := (stable he (h _ ha _ hu _ hb _ hv)).1
  have total : (1-ε)*(‖‖x‖⁻¹ • (a-u)‖^2 + ‖‖x‖⁻¹ • (b-v)‖^2) ≤ 1 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos pn,mul_pow,mul_pow,← mul_add,
      mul_left_comm, inv_pow,inv_mul_le_iff₀ (by positivity : 0 < ‖x‖^2),mul_one]
    exact d
  obtain ⟨i,hi,bi⟩ := hl a ha u hu _ pn.le (by
    linarith only [total,mul_nonneg (sub_nonneg.mpr he'.le) (sq_nonneg ‖‖x‖⁻¹ • (b-v)‖)])
  obtain ⟨j,hj,bj⟩ := hr b hb v hv _ pn.le (by
    linarith only [total,mul_nonneg (sub_nonneg.mpr he'.le) (sq_nonneg ‖‖x‖⁻¹ • (a-u)‖)])
  have hw : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul,pos.ne']
  have near : ‖‖x‖⁻¹ • x - (i+j)‖ ≤ 2*r := by
    rw [show ‖x‖⁻¹ • x = ‖x‖⁻¹ • (a-u)+‖x‖⁻¹ • (b-v) from smul_add _ _ _,
      ← sub_add_sub_comm,two_mul]
    exact (norm_add_le _ _).trans (add_le_add bi bj)
  have nz : i+j ≠ 0 := by
    intro eq
    rw [eq,sub_zero,hw] at near
    exact not_le_of_gt small near
  have mem : i+j ∈ Z := mem_erase.mpr ⟨nz,mem_image.mpr
    ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩
  exact ⟨_,mem_image_of_mem _ mem,(normalize_near hw nz).trans (by linarith)⟩

/-- The logarithmic sample requirement in (21), with explicit confidence. -/
theorem sample_count {X Y c t : ℝ} {k l m : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (size : (k:ℝ)*Real.log X + l*Real.log Y + Real.log 2 + t ≤ c*m) :
    X^k * Y^l * (2 * Real.exp (-(c*m))) ≤ Real.exp (-t) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_exp,Real.log_exp]
  linarith

/-- Conditional two-manifold recovery. X and Y play the roles of C_A N
and C_B N. The two probabilistic inputs concern the sensing map alone. -/
theorem manifold_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → E →ₗ[ℝ] F) (G : Ω → F → E) (P Q : E → E)
    (hp : Project S 0 P) (hq : Project T 0 Q)
    (sep : Apart S T ε) (hd : 0 ≤ δ) (he : 0 ≤ ε) (cond : δ*(3+7*ε) < 1-11*ε)
    (gram : ∀ ω x y, (1+δ)*⟪x,G ω y⟫_ℝ = ⟪A ω x,y⟫_ℝ)
    (hl : ConeCover S ε r L) (hr : ConeCover T ε r R) (small : 2*r < 1)
    (hk : 0 ≤ K) (fine : 2*K^2*(4*r) ≤ δ/2)
    {X Y c t p₀ : ℝ} {k l m : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (lc : (L.card:ℝ) ≤ X^k) (rc : (R.card:ℝ) ≤ Y^l)
    (cap : μ.real {ω | ¬ Cap (A ω) K} ≤ p₀)
    (tail : ∀ y : E, ‖y‖ = 1 →
      μ.real {ω | δ/2 < |‖A ω y‖^2 - 1|} ≤ 2*Real.exp (-(c*m)))
    (size : (k:ℝ)*Real.log X + l*Real.log Y + Real.log 2 + t ≤ c*m) :
    μ.real (failure A G P Q S T) ≤ p₀ + Real.exp (-t) := by
  obtain ⟨net,n,mesh⟩ := combine sep he (by nlinarith) hl hr small
  apply (failure_bound μ A G P Q mesh hk fine hp hq sep hd he cond gram cap tail).trans
  have bound : (net.card:ℝ) ≤ (L.card:ℝ) * R.card := by exact_mod_cast n
  have h := bound.trans (mul_le_mul lc rc (by positivity) (by positivity))
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ 2*Real.exp (-(c*m)))).trans (sample_count hx hy size))

end Papers.Incoherent
