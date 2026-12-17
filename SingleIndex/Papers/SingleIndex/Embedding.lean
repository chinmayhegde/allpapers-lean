import Papers.SingleIndex.SampledRows

open Real Finset MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex
open Process Symmetry Sampling

namespace Symmetry
variable {I W : Type} [Fintype I] {m : ℕ} {p : I → ℝ} {f : W → I → ℝ} {M : ℝ}

theorem deviation_at (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ w i, |f w i| ≤ M) (s : Sample m I) (w : W) :
    |total f s w - m * ∑ i, p i * f w i| ≤ deviation p f s := by
  refine le_ciSup (f := fun v => |total f s v - m * ∑ i, p i * f v i|) ?_ w
  refine ⟨m*M + m*M, ?_⟩
  rintro _ ⟨v,rfl⟩
  refine (abs_sub _ _).trans (add_le_add (bounded hf s v) ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ i, p i * M)
  · apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hf v i) (hp _)
  rw [← sum_mul,ht,one_mul]

/-- Probability of failure at any parameter for the empirical mean. -/
def failure (m : ℕ) (p : I → ℝ) (f : W → I → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ s : Sample m I, if ∃ w, t < |total f s w / m - ∑ i, p i * f w i|
    then mass p s else 0

theorem markov_uniform [Nonempty W] [NeZero m] (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ w i, |f w i| ≤ M) {t δ : ℝ} (h : 0 < t)
    (budget : ∑ s : Sample m I, mass p s * deviation p f s ≤ δ * (m*t)) :
    failure m p f t ≤ δ := by
  classical
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_of_mul_le_mul_right _ (mul_pos hm h)
  refine le_trans ?_ budget
  rw [failure,sum_mul]
  apply sum_le_sum
  intro s _
  have hmass : 0 ≤ mass p s := prod_nonneg fun _ _ => hp _
  split
  · next hb =>
      obtain ⟨w,hw⟩ := hb
      apply mul_le_mul_of_nonneg_left _ hmass
      refine le_trans ?_ (deviation_at hp ht hf s w)
      rw [mul_comm (m:ℝ), ← le_div_iff₀ hm]
      rw [show |total f s w - m * ∑ i, p i * f w i| / m =
        |(total f s w - m * ∑ i, p i * f w i) / m| by rw [abs_div,abs_of_pos hm],
        sub_div,mul_div_cancel_left₀ _ hm.ne']
      exact hw.le
  rw [zero_mul]
  exact mul_nonneg hmass (max_nonneg _)

end Symmetry

namespace Rows
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Rows I E) {m : ℕ}

abbrev UnitBall (E : Type) [NormedAddCommGroup E] := {x : E // ‖x‖ ≤ 1}

def linear : FunctionClass 1 := ⟨id,rfl,by intros; simp⟩
def linearLoss := X.loss (fun w : UnitBall E => w.val) linear linear

omit [FiniteDimensional ℝ E] in
theorem linearLoss_eq (w : UnitBall E) (i : I) :
    X.linearLoss (w,⟨0,by simp⟩) i = ⟪X.v i,w.val⟫^2 := by
  simp [linearLoss,loss,pred,linear,mul_div_cancel_left₀ _ (X.qp i).ne']

theorem matrix_sq (s : Sample m I) :
    ‖X.matrix s‖^2 ≤ (m:ℝ) + Symmetry.deviation X.p X.linearLoss s := by
  letI : Nonempty (UnitBall E) := ⟨0,by simp⟩
  have hn : 0 ≤ Symmetry.deviation X.p X.linearLoss s := max_nonneg _
  have hp : 0 ≤ (m:ℝ) + Symmetry.deviation X.p X.linearLoss s := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr
    (ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) ?_) |>.trans_eq (sq_sqrt hp)
  intro x hx
  let w : UnitBall E := ⟨x,hx.le⟩
  have h := Symmetry.deviation_at X.pn X.prob
    (X.loss_le (fun u : UnitBall E => u.val) (fun u => u.property) zero_lt_one linear linear)
    s (w,⟨0,by simp⟩)
  change |total X.linearLoss s (w,⟨0,by simp⟩) -
    m * ∑ i, X.p i * X.linearLoss (w,⟨0,by simp⟩) i| ≤ Symmetry.deviation X.p X.linearLoss s at h
  simp only [total,linearLoss_eq,X.iso,show w.val = x from rfl,hx,one_pow,mul_one] at h
  rw [norm_formula]
  simp only [row]
  exact sqrt_le_sqrt (by linarith [(le_abs_self _).trans h])

variable [MeasurableSpace E] [BorelSpace E] [NeZero m]

/-- A self-bounding argument replaces the matrix concentration input.
Apply the fixed-link estimate to the identity on the unit ball, then solve
r² ≤ m + 2Kr for the root-mean-square operator norm r. -/
theorem rms_bound : X.rms m ≤ √(m:ℝ) + 2*X.K m := by
  letI : Nonempty (UnitBall E) := ⟨0,by simp⟩
  have h := X.fixed_first (m := m) (fun u : UnitBall E => u.val) (fun u => u.property)
    zero_lt_one zero_lt_one linear
  simp only [one_pow,mul_one] at h
  have hsq : X.rms m ^ 2 ≤ (m:ℝ) + 2 * X.K m * X.rms m := by
    rw [rms,sq_sqrt (sum_nonneg fun s _ => mul_nonneg (X.mn _) (sq_nonneg _))]
    refine (sum_le_sum (s := univ) (fun s _ =>
      mul_le_mul_of_nonneg_left (X.matrix_sq s) (X.mn s))).trans ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,X.normed,one_mul]
    exact add_le_add le_rfl h
  have hk := X.K_nonneg m
  by_contra! he
  have h₁ : √(m:ℝ) < X.rms m := by linarith
  have h₂ : √(m:ℝ) < X.rms m - 2*X.K m := by linarith
  have h₃ := mul_lt_mul_of_pos_left h₂ ((sqrt_nonneg _).trans_lt h₁)
  linarith only [hsq,h₃,mul_le_mul_of_nonneg_right h₁.le (sqrt_nonneg (m:ℝ)),sq_sqrt (Nat.cast_nonneg m)]

/-- Uniform fixed-link embedding with explicit confidence cost. The
first-moment argument pays δ⁻² in sample size, unlike the printed log(1/δ). -/
theorem fixed_embedding {W : Type} [Nonempty W] {L R ε δ : ℝ} (w : W → E)
    (hw : ∀ x, ‖w x‖ ≤ R) (hR : 0 < R) (hL : 0 < L)
    (f : FunctionClass L) (he : 0 < ε)
    (budget : 2*X.K m*L^2*(√(m:ℝ) + 2*X.K m) ≤ δ*m*ε) :
    failure m X.p (X.loss w f f) (ε * R^2) ≤ δ := by
  apply markov_uniform X.pn X.prob (X.loss_le w hw hL f f) (by positivity)
  have hk := X.K_nonneg m
  refine (X.fixed_first w hw hR hL f).trans ?_
  refine (mul_le_mul_of_nonneg_left X.rms_bound (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right budget (sq_nonneg R)]

end Rows
end Papers.SingleIndex
