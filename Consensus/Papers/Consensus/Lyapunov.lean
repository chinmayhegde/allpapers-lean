import Papers.Consensus.Mixing
import Papers.Consensus.Objectives

/-! Descent with the mixing penalty and the change of objective at each step. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Papers.Consensus
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
variable {P : E →ₗ[ℝ] E} {α β γ R : ℝ}

def penalty (P : E →ₗ[ℝ] E) (x : E) : ℝ := ⟪x,x-P x⟫_ℝ / 2

def lyapunov (P : E →ₗ[ℝ] E) (f : E → ℝ) (α : ℝ) (x : E) : ℝ :=
  f x + α⁻¹ * penalty P x

def direction (P : E →ₗ[ℝ] E) (α : ℝ) (x g : E) := g + α⁻¹ • (x-P x)

theorem identity7 (P : E →ₗ[ℝ] E) (ha : 0 < α) (x g : E) :
    P x - α • g = x - α • direction P α x g := by
  rw [direction,smul_add,smul_inv_smul₀ ha.ne']
  abel

theorem Mixing.expand (h : Mixing P) (x v : E) :
    penalty P (x+v) = penalty P x + ⟪x-P x,v⟫_ℝ + penalty P v := by
  simp only [penalty,map_add,inner_sub_right,inner_add_left,inner_add_right,inner_sub_left]
  rw [← h.symm x v,real_inner_comm x v,real_inner_comm (P x) v]
  ring

/-- The penalty contributes R/α to smoothness. R = 1 always works here,
and a sharper bound on I-P can be used. -/
theorem Mixing.smooth (h : Mixing P) (f : E → ℝ) (x grad : E)
    (ha : 0 < α) (obj : ∀ v, f (x+v) ≤ f x+⟪grad,v⟫_ℝ+γ/2*‖v‖^2)
    (op : ∀ v, ⟪v,v-P v⟫_ℝ ≤ R*‖v‖^2) (v : E) :
    lyapunov P f α (x+v) ≤ lyapunov P f α x + ⟪direction P α x grad,v⟫_ℝ +
      (γ+α⁻¹*R)/2*‖v‖^2 := by
  rw [lyapunov,lyapunov,h.expand,direction,inner_add_left,real_inner_smul_left]
  unfold penalty
  linarith only [obj v, mul_le_mul_of_nonneg_left (op v) (inv_pos.mpr ha).le]

theorem Mixing.penalty_cap (h : Mixing P) (v : E) : ⟪v,v-P v⟫_ℝ ≤ 1*‖v‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,one_mul]
  exact sub_le_self _ (h.pos v)

theorem one_step (h : Mixing P) (f : E → ℝ) (x grad : E)
    (ha : 0 < α) (obj : ∀ v, f (x+v) ≤ f x+⟪grad,v⟫_ℝ+γ/2*‖v‖^2)
    (op : ∀ v, ⟪v,v-P v⟫_ℝ ≤ R*‖v‖^2) (g : E) :
    lyapunov P f α (P x - α • g) ≤ lyapunov P f α x -
      α*⟪direction P α x grad,direction P α x g⟫_ℝ +
      (γ+α⁻¹*R)/2*α^2*‖direction P α x g‖^2 := by
  have ht := h.smooth f x grad ha obj op (-(α • direction P α x g))
  rw [← sub_eq_add_neg,← identity7 _ ha,inner_neg_right,real_inner_smul_right,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow] at ht
  linarith

/-- A finite joint distribution can include the history and the fresh sample.
Neither an interchange of dependent averages nor a pathwise descent assumption is needed. -/
theorem expected_step (h : Mixing P) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (f : E → ℝ)
    (x g grad : Ω → E) (ha : 0 < α)
    (obj : ∀ a v, f (x a+v) ≤ f (x a)+⟪grad a,v⟫_ℝ+γ/2*‖v‖^2)
    (op : ∀ v, ⟪v,v-P v⟫_ℝ ≤ R*‖v‖^2) :
    let y := fun a => P (x a) - α • g a
    let d := fun a => direction P α (x a) (grad a)
    let j := fun a => direction P α (x a) (g a)
    (∑ a, p a * lyapunov P f β (y a)) ≤
      (∑ a, p a * lyapunov P f α (x a)) - α*(∑ a, p a * ⟪d a,j a⟫_ℝ) +
      (γ+α⁻¹*R)/2*α^2*(∑ a, p a*‖j a‖^2) +
      (β⁻¹-α⁻¹)*(∑ a, p a * penalty P (y a)) := by
  intro y d j
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have ho := mul_le_mul_of_nonneg_left (one_step h f _ _ ha (obj a) op (g a)) (hp a)
  unfold y d j lyapunov
  unfold lyapunov at ho
  linarith only [ho]

theorem variable_descent (h : Mixing P) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (f : E → ℝ)
    (x g grad : Ω → E) (ha : 0 < α) (hg : 0 ≤ γ) (hr : 0 ≤ R)
    (obj : ∀ a v, f (x a+v) ≤ f (x a)+⟪grad a,v⟫_ℝ+γ/2*‖v‖^2)
    (op : ∀ v, ⟪v,v-P v⟫_ℝ ≤ R*‖v‖^2)
    (ζ B Q : ℝ) :
    let y := fun a => P (x a) - α • g a
    let d := fun a => direction P α (x a) (grad a)
    let j := fun a => direction P α (x a) (g a)
    let D := ∑ a, p a*‖d a‖^2
    let H := γ+α⁻¹*R
    ζ*D ≤ (∑ a, p a * ⟪d a,j a⟫_ℝ) →
    (∑ a, p a*‖j a‖^2) ≤ Q+B*D →
    (∑ a, p a * lyapunov P f β (y a)) - (∑ a, p a * lyapunov P f α (x a)) ≤
      -(ζ-H/2*α*B)*α*D + H/2*α^2*Q + (β⁻¹-α⁻¹)*(∑ a, p a * penalty P (y a)) := by
  intro y d j D H align moment
  have ht := expected_step (β:=β) h p hp f x g grad ha obj op
  have hd := descent ha.le (show 0 ≤ γ+α⁻¹*R by positivity)
    (sub_le_iff_le_add.mpr ht) align moment
  rw [← sub_le_iff_le_add, sub_right_comm]
  exact hd

/-- Iterating a time-dependent contraction, including a separate perturbation
at each index. -/
theorem product_bound (D r e : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, D (i+1) ≤ r i*D i + e i) (m : ℕ) :
    D m ≤ (∏ i ∈ range m, r i)*D 0 +
      ∑ i ∈ range m, e i * ∏ j ∈ range m, if i < j then r j else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have old : (∑ i ∈ range m, e i * ∏ j ∈ range (m+1), if i < j then r j else 1) =
        (∑ i ∈ range m, e i * ∏ j ∈ range m, if i < j then r j else 1) * r m := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [prod_range_succ,if_pos (mem_range.mp hi)]; ring
    have new : (∏ j ∈ range (m+1), if m < j then r j else 1) = 1 :=
      prod_eq_one (fun j hj => if_neg (by have := mem_range.mp hj; omega))
    rw [prod_range_succ,sum_range_succ,old,new]
    linarith only [h m,mul_le_mul_of_nonneg_left ih (hr m)]
end Papers.Consensus
