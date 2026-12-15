import Papers.Embedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.Core
import Papers.Generative.PGD

open scoped InnerProductSpace
namespace Papers.GAN
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- PGD-GAN with a squared secant lower bound allowing additive slack τ. -/
theorem residual (A : E →ₗ[ℝ] F) {x z u w : E} {γ β τ : ℝ}
    (hg : 0 < γ) (hb : 0 ≤ β)
    (step : ∀ v, ⟪v,β • (x-w)⟫_ℝ = ⟪A v,A (x-u)⟫_ℝ)
    (proj : ‖z-w‖ ≤ ‖u-w‖)
    (lower : γ*‖x-u‖^2 ≤ ‖A (x-u)‖^2 + τ)
    (upper : ‖A (z-x)‖^2 ≤ β*‖z-x‖^2) :
    ‖A (z-u)‖^2 ≤ (β/γ-1)*‖A (x-u)‖^2 + β/γ*τ := by
  have hp := Generative.projection (x := x) (z := z) (w := w) (u := u)
    (ε := 0) hb rfl (by simpa using pow_le_pow_left₀ (norm_nonneg _) proj 2)
  rw [step,step,← neg_sub x u,map_neg,inner_neg_left,real_inner_self_eq_norm_sq,norm_neg] at hp
  rw [show z-u = z-x+(x-u) by abel,map_add,norm_add_sq_real,sub_mul,one_mul,
      sub_add_eq_add_sub,← mul_add,div_mul_eq_mul_div,le_sub_iff_add_le,le_div_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_left lower hb,mul_le_mul_of_nonneg_left upper hg.le,
    mul_le_mul_of_nonneg_left hp hg.le]

/-- Nonzero slack alone cannot imply injectivity, even in dimension one. -/
theorem slack_example :
    ∃ (A : ℝ →ₗ[ℝ] ℝ) (x y : ℝ), x ≠ y ∧ A x = A y ∧
      ‖x-y‖^2 ≤ ‖A (x-y)‖^2 + 1 := by
  exact ⟨0,0,1,by norm_num,by simp,by simp⟩

theorem trajectory (A : E →ₗ[ℝ] F) (x w : ℕ → E) (u : E) {γ β τ : ℝ}
    (hg : 0 < γ) (hgb : γ ≤ β) (cond : β < 2*γ)
    (step : ∀ i v, ⟪v,β • (x i-w i)⟫_ℝ = ⟪A v,A (x i-u)⟫_ℝ)
    (proj : ∀ i, ‖x (i+1)-w i‖ ≤ ‖u-w i‖)
    (lower : ∀ i, γ*‖x i-u‖^2 ≤ ‖A (x i-u)‖^2+τ)
    (upper : ∀ i, ‖A (x (i+1)-x i)‖^2 ≤ β*‖x (i+1)-x i‖^2) (n : ℕ) :
    let q := β/γ-1
    let floor := β*τ/(2*γ-β)
    ‖A (x n-u)‖^2 ≤ q^n*‖A (x 0-u)‖^2 + (1-q^n)*floor ∧
    γ*‖x n-u‖^2 ≤ q^n*‖A (x 0-u)‖^2 + (1-q^n)*floor + τ := by
  have hq : 0 ≤ β/γ-1 := sub_nonneg.mpr ((one_le_div hg).mpr hgb)
  have eq : (1-(β/γ-1))*(β*τ/(2*γ-β)) = β/γ*τ := by
    have h : 0 < 2*γ-β := by linarith
    field_simp; ring
  have h := iterate_bound (fun i => ‖A (x i-u)‖^2) _ (β*τ/(2*γ-β)) hq
    (fun i => by
      rw [eq]
      exact residual A hg (hg.le.trans hgb) (step i) (proj i) (lower i) (upper i)) n
  exact ⟨h,(lower n).trans (add_le_add_right h _)⟩
end Papers.GAN

open MeasureTheory Metric Filter Module Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal Topology
namespace Papers.GAN
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {S : Set E} {γ β : ℝ}

/-- Closed range permits exact projections even for nonconvex generators. -/
theorem nearest (cl : IsClosed S) (init : (0:E) ∈ S) (z : E) :
    ∃ x ∈ S, ∀ u ∈ S, ‖x-z‖ ≤ ‖u-z‖ := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨x,hx,eq⟩ := cl.exists_infDist_eq_dist ⟨_,init⟩ z
  refine ⟨x,hx,fun u hu => ?_⟩
  rw [norm_sub_rev,norm_sub_rev u,← dist_eq_norm,← dist_eq_norm,← eq]
  exact infDist_le_dist_of_mem hu

def gradient (A : E →ₗ[ℝ] F) (y : F) (β : ℝ) (v : E) :=
  v - β⁻¹ • LinearMap.adjoint A (A v-y)

theorem gradient_spec (A : E →ₗ[ℝ] F) (y : F) (hb : 0 < β) (x v : E) :
    ⟪v,β • (x-gradient A y β x)⟫_ℝ = ⟪A v,A x-y⟫_ℝ := by
  rw [gradient,sub_sub_cancel,smul_smul,mul_inv_cancel₀ hb.ne',one_smul,
    LinearMap.adjoint_inner_right]

def run (cl : IsClosed S) (init : (0:E) ∈ S) (A : E →ₗ[ℝ] F) (y : F) (β : ℝ) : ℕ → E
  | 0 => 0
  | i+1 => (nearest cl init (gradient A y β (run cl init A y β i))).choose

theorem feasible (cl : IsClosed S) (init : (0:E) ∈ S) (A : E →ₗ[ℝ] F) (y : F) (i : ℕ) :
    run cl init A y β i ∈ S := by
  cases i with
  | zero => exact init
  | succ i => exact (nearest cl init _).choose_spec.1

theorem finite_error (cl : IsClosed S) (init : (0:E) ∈ S) (A : E →ₗ[ℝ] F)
    (hg : 0 < γ) (hgb : γ ≤ β) (cond : β < 2*γ) {τ : ℝ}
    (lower : ∀ x ∈ S, ∀ u ∈ S, γ*‖x-u‖^2 ≤ ‖A (x-u)‖^2+τ)
    (upper : ∀ x ∈ S, ∀ u ∈ S, ‖A (x-u)‖^2 ≤ β*‖x-u‖^2)
    (u : E) (hu : u ∈ S) (n : ℕ) :
    let q := β/γ-1
    γ*‖run cl init A (A u) β n - u‖^2 ≤
      q^n * ‖A u‖^2 + (1-q^n)*(β*τ/(2*γ-β)) + τ := by
  let x := run cl init A (A u) β
  have ok (i : ℕ) : x i ∈ S := feasible cl init A (A u) i
  have h := trajectory A x (fun i => gradient A (A u) β (x i)) u hg hgb cond
    (fun i v => by rw [map_sub]; exact gradient_spec A (A u) (hg.trans_le hgb) (x i) v)
    (fun i => (nearest cl init _).choose_spec.2 u hu)
    (fun i => lower _ (ok i) u hu) (fun i => upper _ (ok (i+1)) _ (ok i)) n
  have h0 : x 0 = 0 := rfl
  simpa only [h0,zero_sub,map_neg,norm_neg] using h.2

theorem converges (cl : IsClosed S) (init : (0:E) ∈ S) (A : E →ₗ[ℝ] F)
    (hg : 0 < γ) (hgb : γ ≤ β) (cond : β < 2*γ)
    (lower : ∀ x ∈ S, ∀ u ∈ S, γ*‖x-u‖^2 ≤ ‖A (x-u)‖^2)
    (upper : ∀ x ∈ S, ∀ u ∈ S, ‖A (x-u)‖^2 ≤ β*‖x-u‖^2)
    (u : E) (hu : u ∈ S) :
    Tendsto (run cl init A (A u) β) atTop (𝓝 u) := by
  have hq : 0 ≤ β/γ-1 := sub_nonneg.mpr ((one_le_div hg).mpr hgb)
  have lt : β/γ-1 < 1 := by rw [sub_lt_iff_lt_add,div_lt_iff₀ hg]; linarith
  have lim := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).mul_const
    (‖A u‖^2)).div_const γ).sqrt
  rw [zero_mul,zero_div,Real.sqrt_zero] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) _
  intro n
  have h := finite_error cl init A hg hgb cond (τ := 0)
    (by simpa using lower) upper u hu n
  simp only [mul_zero,zero_div,add_zero] at h
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hg).mpr (by rw [mul_comm]; exact h))

/-- Corrected Theorem 2.2, uniform over targets. The two random
events need not be independent and need not have the same failure rate. -/
theorem theorem22 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → E →ₗ[ℝ] F) (cl : IsClosed S) (init : (0:E) ∈ S)
    (hg : 0 < γ) (hgb : γ ≤ β) (cond : β < 2*γ) {p q : ℝ≥0∞}
    (lo : μ {w | ¬∀ x ∈ S, ∀ u ∈ S, γ*‖x-u‖^2 ≤ ‖A w (x-u)‖^2} ≤ p)
    (hi : μ {w | ¬∀ x ∈ S, ∀ u ∈ S, ‖A w (x-u)‖^2 ≤ β*‖x-u‖^2} ≤ q) :
    μ {w | ¬∀ u ∈ S, Tendsto (run cl init (A w) (A w u) β) atTop (𝓝 u)} ≤ p+q := by
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add lo hi))
  apply measure_mono
  intro w bad
  by_contra h
  exact bad (converges cl init _ hg hgb cond (not_not.mp (fun a => h (.inl a)))
    (not_not.mp (fun a => h (.inr a))))

theorem gaussian {V I : Type} [Fintype V] {n k : ℕ} {a : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : a < 1/3)
    (P : Finset I) (U : I → Submodule ℝ (Vec V)) (dim : ∀ i ∈ P, finrank ℝ (U i) ≤ k)
    {X : Set (Vec V)} (cl : IsClosed X) (init : (0:Vec V) ∈ X)
    (cover : ∀ x ∈ X, ∃ i ∈ P, x ∈ U i) :
    iid V n {r | ¬∀ x ∈ X, Tendsto (run cl init (matrix r) (matrix r x) (1+a)) atTop (𝓝 x)}
      ≤ (P.card:ℝ≥0∞)^2 * risk n (2*k) a := by
  apply le_trans _ (secants hn ha (by linarith) P U dim cover)
  apply measure_mono
  intro r bad ok
  exact bad (converges cl init _ (γ := 1-a) (by linarith) (by linarith) (by linarith)
    (fun x hx u hu => (ok x hx u hu).1) (fun x hx u hu => (ok x hx u hu).2))
end
end Papers.GAN
