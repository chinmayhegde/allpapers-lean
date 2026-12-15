import Papers.Consensus.Agreement
import Papers.Consensus.Lyapunov

/-! Finite-support stochastic trajectories. A sample can encode all random
choices up to the horizon, so iterates and sampled gradients can be dependent. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Papers.Consensus

structure Process (E Ω : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω] where
  P : E →ₗ[ℝ] E
  mix : Mixing P
  R : ℝ
  hr : 0 ≤ R
  op : ∀ v, ⟪v,v-P v⟫_ℝ ≤ R*‖v‖^2
  p : Ω → ℝ
  pos : ∀ a, 0 ≤ p a
  mass : ∑ a, p a = 1
  f : E → ℝ
  x : ℕ → Ω → E
  g : ℕ → Ω → E
  grad : ℕ → Ω → E
  α : ℕ → ℝ
  step_pos : ∀ n, 0 < α n
  iterate : ∀ n a, x (n+1) a = P (x n a) - α n • g n a
  γ : ℝ
  smooth_nonneg : 0 ≤ γ
  smooth : ∀ n a v, f (x n a+v) ≤ f (x n a)+⟪grad n a,v⟫_ℝ+γ/2*‖v‖^2

namespace Process
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (s : Process E Ω)

def V (n : ℕ) := ∑ a, s.p a * lyapunov s.P s.f (s.α n) (s.x n a)
def D (n : ℕ) := ∑ a, s.p a * ‖direction s.P (s.α n) (s.x n a) (s.grad n a)‖^2
def H (n : ℕ) := s.γ+(s.α n)⁻¹*s.R
def drift (n : ℕ) := ((s.α (n+1))⁻¹-(s.α n)⁻¹) *
  ∑ a, s.p a * penalty s.P (s.x (n+1) a)
def forcing (Q : ℝ) (n : ℕ) := s.H n/2*(s.α n)^2*Q+s.drift n

structure Moments (ζ B Q : ℝ) : Prop where
  align : ∀ n, ζ*s.D n ≤ ∑ a, s.p a *
    ⟪direction s.P (s.α n) (s.x n a) (s.grad n a),direction s.P (s.α n) (s.x n a) (s.g n a)⟫_ℝ
  bound : ∀ n, (∑ a, s.p a * ‖direction s.P (s.α n) (s.x n a) (s.g n a)‖^2) ≤ Q+B*s.D n

theorem nonnegative (n : ℕ) : 0 ≤ s.D n :=
  sum_nonneg fun a _ => mul_nonneg (s.pos a) (sq_nonneg _)

variable {ζ B Q : ℝ}

theorem lemma2 (h : s.Moments ζ B Q) (n : ℕ) :
    s.V (n+1) - s.V n ≤ -(ζ-s.H n/2*s.α n*B)*s.α n*s.D n + s.forcing Q n := by
  have hd := variable_descent (β:=s.α (n+1)) s.mix s.p s.pos s.f (s.x n) (s.g n) (s.grad n)
    (s.step_pos n) s.smooth_nonneg s.hr (s.smooth n) s.op ζ B Q (h.align n) (h.bound n)
  unfold V H forcing drift D
  simp only [s.iterate,← add_assoc,H]
  exact hd

theorem drop (h : s.Moments ζ B Q) (step : ∀ n, s.H n*s.α n*B ≤ ζ) (n : ℕ) :
    s.V (n+1)-s.V n ≤ -(ζ/2)*s.α n*s.D n + s.forcing Q n := by
  linarith only [s.lemma2 h n,
    mul_le_mul_of_nonneg_right (step n) (mul_nonneg (s.step_pos n).le (s.nonnegative n))]

/-- This product bound keeps both changes in smoothness and the objective drift. -/
theorem theorem3_variable (h : s.Moments ζ B Q) (hz : 0 ≤ ζ)
    (step : ∀ n, s.H n*s.α n*B ≤ ζ) (μ : ℝ) (rate : ∀ n, s.α n*μ*ζ ≤ 1)
    (low : ℕ → ℝ) (mono : Monotone low) (pl : ∀ n, 2*μ*(s.V n-low n) ≤ s.D n) (m : ℕ) :
    let r := fun i => 1-s.α i*μ*ζ
    s.V m-low m ≤ (∏ i ∈ range m, r i)*(s.V 0-low 0) +
      ∑ i ∈ range m, s.forcing Q i * ∏ j ∈ range m, if i < j then r j else 1 := by
  intro r
  apply product_bound (fun n => s.V n-low n) r (s.forcing Q) (fun n => sub_nonneg.mpr (rate n)) _ m
  intro n
  unfold r
  dsimp only
  linarith only [s.drop h step n, mono (show n ≤ n+1 by omega),
    mul_le_mul_of_nonneg_left (pl n) (mul_nonneg hz (s.step_pos n).le)]

theorem theorem4_variable (h : s.Moments ζ B Q) (hz : 0 < ζ)
    (step : ∀ n, s.H n*s.α n*B ≤ ζ) (m : ℕ) {l : ℝ} (bound : l ≤ s.V m) :
    ∑ i ∈ range m, s.α i * s.D i ≤
      2 * (s.V 0-l + ∑ i ∈ range m, s.forcing Q i)/ζ := by
  have aux (n : ℕ) : (∑ i ∈ range n, s.α i*s.D i)*ζ ≤
      2*(s.V 0-s.V n + ∑ i ∈ range n, s.forcing Q i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih,s.drop h step n]
  rw [le_div_iff₀ hz]
  linarith only [aux m,bound]

theorem fixed_descent (h : s.Moments ζ B Q) (constant : ∀ n, s.α n = s.α 0) (n : ℕ) :
    s.V (n+1)-s.V n ≤ -(ζ-s.H 0/2*s.α 0*B)*s.α 0*s.D n + s.H 0/2*(s.α 0)^2*Q := by
  simpa only [forcing,drift,H,constant n,constant (n+1),sub_self,zero_mul,add_zero]
    using s.lemma2 h n

theorem theorem1 (h : s.Moments ζ B Q) (constant : ∀ n, s.α n = s.α 0)
    (hz : 0 < ζ) (step : s.H 0*s.α 0*B ≤ ζ) {μ : ℝ} (hm : 0 < μ)
    (rate : s.α 0*μ*ζ ≤ 1) {l : ℝ} (pl : ∀ n, 2*μ*(s.V n-l) ≤ s.D n) (m : ℕ) :
    let a := s.α 0
    let q := 1-a*μ*ζ
    s.V m-l ≤ q^m*(s.V 0-l)+(1-q^m)*(s.H 0/2*a^2*Q/(a*μ*ζ)) :=
  strongly_convex s.V s.D (s.step_pos 0) hz hm step rate s.nonnegative pl
    (s.fixed_descent h constant) m

theorem theorem2 (h : s.Moments ζ B Q) (constant : ∀ n, s.α n = s.α 0)
    (hz : 0 < ζ) (step : s.H 0*s.α 0*B ≤ ζ) {l : ℝ} (bound : ∀ n, l ≤ s.V n) (m : ℕ) :
    ∑ i ∈ range m, s.D i ≤ s.H 0*m*s.α 0*Q/ζ + 2*(s.V 0-l)/(ζ*s.α 0) :=
  nonconvex s.V s.D (s.step_pos 0) hz step s.nonnegative bound (s.fixed_descent h constant) m
end Process
end Papers.Consensus
