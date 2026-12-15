import Papers.Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The Lyapunov lower bound, a sample-gradient bound, and a restriction on
simultaneously assuming global Lipschitz continuity and strong convexity. -/
open Filter Finset
open scoped InnerProductSpace NNReal
namespace Papers.Consensus

theorem coercive_lower {E : Type*} [TopologicalSpace E] (f : E → ℝ) (hc : Continuous f)
    (ht : Tendsto f (cocompact E) atTop) : ∃ m, ∀ x, m ≤ f x := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (ht.eventually (eventually_ge_atTop 0))
  by_cases hn : K.Nonempty
  · obtain ⟨z,_,hm⟩ := hK.exists_isMinOn hn hc.continuousOn
    refine ⟨min (f z) 0, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (min_le_left _ _).trans (hm hx)
    · exact (min_le_right _ _).trans (h hx)
  exact ⟨0,fun x => h (show x ∈ Kᶜ from fun hx => hn ⟨x,hx⟩)⟩

variable {I E X : Type*} [Fintype I] [NormedAddCommGroup E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Lemma 3. A single lower bound works globally, even if the step size changes. -/
theorem lemma3 (f : I → E → ℝ) (hc : ∀ i, Continuous (f i))
    (ht : ∀ i, Tendsto (f i) (cocompact E) atTop) (readout : I → X → E)
    (P : X →ₗ[ℝ] X) (mix : ∀ x, 0 ≤ ⟪x,x-P x⟫_ℝ) {c : ℝ} (h : 0 ≤ c) :
    ∃ m : ℝ, ∀ α : ℝ, 0 < α → ∀ x : X,
      m ≤ c * (∑ i, f i (readout i x)) + (1/(2*α))*⟪x,x-P x⟫_ℝ := by
  choose b hb using fun i => coercive_lower (f i) (hc i) (ht i)
  refine ⟨c*∑ i, b i, fun α ha x => ?_⟩
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i _) h)
    (mul_nonneg (by positivity) (mix x))

/-- Bounds for individual sampled functions give the Euclidean stack constant,
without interchanging a norm and an expectation. -/
theorem lemma4 [NormedSpace ℝ E] {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (mass : ∑ a, p a = 1) (f : Ω → I → E → ℝ) (L : I → ℝ≥0)
    (lip : ∀ a i, LipschitzWith (L i) (f a i)) (x : Ω → I → E) :
    ∑ a, p a * ‖(WithLp.equiv 2 (I → E →L[ℝ] ℝ)).symm
          (fun i => fderiv ℝ (f a i) (x a i))‖ ≤ Real.sqrt (∑ i, (L i : ℝ)^2) := by
  let B := Real.sqrt (∑ i, (L i : ℝ)^2)
  calc
    _ ≤ ∑ a, p a * B := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp a)
      apply Real.le_sqrt_of_sq_le
      rw [PiLp.norm_sq_eq_of_L2]
      apply sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_fderiv_le_of_lipschitz ℝ (x₀:=x a i) (lip a i)) 2
    _ = _ := by rw [← sum_mul, mass, one_mul]

/-- On an unbounded line, no globally Lipschitz objective admits a positive
global quadratic lower model at zero. This includes differentiable strong convexity. -/
theorem incompatible_global_assumptions (f : ℝ → ℝ) (g L H : ℝ)
    (lip : ∀ x, f x-f 0 ≤ L*|x|) (pos : 0 < H)
    (lower : ∀ x, f 0 + g*x + H/2*x^2 ≤ f x) : False := by
  let t := (2*|L-g| + 1)/H
  have ht : 0 < t := by unfold t; positivity
  have he : t*H = 2*|L-g|+1 := div_mul_cancel₀ _ pos.ne'
  have h := lip t
  rw [abs_of_pos ht] at h
  linarith only [h,lower t,ht,mul_le_mul_of_nonneg_right (le_abs_self (L-g)) ht.le,
    congrArg (fun z => z*t) he]
end Papers.Consensus
