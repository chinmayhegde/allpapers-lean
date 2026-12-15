import Papers.SingleIndex.Averages

open Real MeasureTheory Finset
noncomputable section
namespace Papers.SingleIndex.Rows
open Sampling Symmetry Process Gaussian LogLinks

variable {I E W : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Rows I E) {m : ℕ} {L R r η : ℝ}

def allLoss (L : ℝ) (w : W → E) (t : (FunctionClass L × FunctionClass L) × W × W) :=
  X.loss w t.1.1 t.1.2 t.2

def width (r : ℝ) := log (1+1/r)

theorem width_pos (hr : 0 < r) : 0 < width r :=
  log_pos (lt_add_of_pos_right _ (by positivity))

def slopeCost (m : ℕ) (r : ℝ) := 2624 * (4 * (16*width r*X.b) * (16*√10)) + 2*X.K m

def rareCost (r η : ℝ) := 2624 * 16 * X.b^2 * √(160 * width r / η)

def expense (r η : ℝ) (s : Sample m I) :=
  X.slopeCost m r * ‖X.matrix s‖ + X.rareCost r η * √((X.small r s).card:ℝ) +
    8*η*(‖X.envelope r s‖ * ‖X.matrix s‖)

def budget (m : ℕ) (r η : ℝ) :=
  X.slopeCost m r * (√(m:ℝ) + 2*X.K m) + X.rareCost r η * X.countCost m r +
    8*η * (X.envelopeCost m r * (√(m:ℝ) + 2*X.K m))

variable [MeasurableSpace E] [BorelSpace E] [NeZero m]

theorem average_expense (hr : 0 < r) (heta : 0 < η) :
    ∑ s : Sample m I, mass X.p s * X.expense r η s ≤ X.budget m r η := by
  have hc : 0 ≤ X.slopeCost m r := by
    have h₁ := X.K_nonneg m
    have h₂ := X.bp
    have h₃ := width_pos hr
    unfold slopeCost
    positivity
  have hd : 0 ≤ X.rareCost r η := by unfold rareCost; positivity
  have hf : 0 ≤ X.envelopeCost m r := sqrt_nonneg _
  simp only [expense,mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (mass X.p _) (X.slopeCost m r),
    mul_left_comm (mass X.p _) (X.rareCost r η),mul_left_comm (mass X.p _) (8*η)]
  rw [← mul_sum,← mul_sum,← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((X.first_le m).trans X.rms_bound) hc)
    (mul_le_mul_of_nonneg_left (X.small_average m r) hd))
    (mul_le_mul_of_nonneg_left ((X.envelope_average m r).trans
      (mul_le_mul_of_nonneg_left X.rms_bound hf)) (by positivity))

variable [Nonempty W] (w : W → E) (hw : ∀ x, ‖w x‖ ≤ R) (hR : 0 < R) (hL : 0 < L)
    (window : ∀ i, X.q i * X.b ≤ 1) (hr : 0 < r) (heta : 0 < η)

include hw hR hL window hr heta in
theorem joint_sign (s : Sample m I) :
    Integrable (process (X.allLoss L w) s) (cube m) ∧
      (∫ b, process (X.allLoss L w) s b ∂cube m) ≤ L^2 * R^2 * X.expense r η s := by
  let D := X.design s w hR hw
  have hwin (i : Fin m) : D.q i * D.M ≤ r*R*(exp (width r) - 1) := by
    rw [width,exp_log (by positivity),add_sub_cancel_left]
    change X.q (s i) * (X.b * R) ≤ _
    rw [← mul_assoc,show r*R*(1/r) = R by field_simp]
    simpa using mul_le_mul_of_nonneg_right (window (s i)) hR.le
  have hcut (i : Fin m) (hi : i ∉ X.small r s) : r*R ≤ D.q i * D.M := by
    have h : r ≤ X.q (s i) * X.b := by simpa [small] using hi
    change _ ≤ X.q (s i)*(X.b*R)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hR.le
  have he : profile D (r*R) = R • X.envelope r s := by
    apply PiLp.ext
    intro j
    change X.b*R + r*R/X.q (s j) = R*(X.b+r/X.q (s j))
    ring
  obtain ⟨hi,h⟩ := D.joint_rows (fun j => X.v (s j)) (X.row s) X.bp (fun _ => X.cap _)
    hR hL symmetric independent (mul_pos hr hR) (width_pos hr) heta hwin _ hcut
  refine ⟨hi,h.trans_eq ?_⟩
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  simp only [expense,slopeCost,rareCost,Design.weightCost,K,entropyCost,costLarge,costSmall,
    Design.B,D,design,Fintype.card_fin]
  ring

include hw hR hL window hr heta in
theorem joint_first :
    ∑ s : Sample m I, mass X.p s * Symmetry.deviation X.p (X.allLoss L w) s ≤
      2 * (L^2 * R^2) * X.budget m r η := by
  letI : Nonempty (FunctionClass L) := ⟨fun _ => 0,rfl,by
    intro x y; rw [sub_zero,abs_zero]; positivity⟩
  have h := transfer X.pn X.prob (f := X.allLoss L w)
    (fun t i => X.loss_le w hw hL _ _ _ i)
    (fun s : Sample m I => L^2*R^2*X.expense r η s) (X.joint_sign w hw hR hL window hr heta)
  simp_rw [mul_left_comm (mass X.p _) (L^2*R^2)] at h
  rw [← mul_sum,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (X.average_expense hr heta) (by positivity))

include hw hR hL window hr heta in
/-- Uniform two-link embedding. The failure event quantifies over both
entire link classes and both weight balls, after the sample is taken. -/
theorem joint_embedding {ε δ : ℝ} (he : 0 < ε)
    (hb : 2*L^2*X.budget m r η ≤ δ*m*ε) :
    failure m X.p (X.allLoss L w) (ε * R^2) ≤ δ := by
  letI : Nonempty (FunctionClass L) := ⟨fun _ => 0,rfl,by
    intro x y; rw [sub_zero,abs_zero]; positivity⟩
  refine markov_uniform (f := X.allLoss L w) (M := (2*L*(X.b*R))^2) X.pn X.prob
    (fun t i => X.loss_le w hw hL t.1.1 t.1.2 t.2 i) (by positivity) ?_
  exact (X.joint_first w hw hR hL window hr heta).trans
    (by linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg R)])

end Papers.SingleIndex.Rows
