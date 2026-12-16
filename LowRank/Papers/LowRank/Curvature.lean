import Papers.LowRank.Scores
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped InnerProductSpace
open Finset
namespace Papers.LowRank
noncomputable section

theorem link_lower {Ω g dg : ℝ → ℝ} {μ : ℝ}
    (hΩ : ∀ x, HasDerivAt Ω (g x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hμ : ∀ x, μ ≤ dg x) (x y : ℝ) :
    μ/2*(y-x)^2 ≤ Ω y - Ω x - g x*(y-x) := by
  let f := fun z => Ω z - μ/2*z^2
  let p := fun z => g z - μ*z
  have df (z) : HasDerivAt f (p z) z := by
    unfold f p
    convert (hΩ z).sub (((hasDerivAt_id' z).pow 2).const_mul (μ/2)) using 1
    ring
  have dp (z) : HasDerivAt p (dg z-μ) z := by
    simpa [p] using (hg z).sub ((hasDerivAt_id' z).const_mul μ)
  have hc : ConvexOn ℝ Set.univ f := convexOn_of_hasDerivWithinAt2_nonneg
    convex_univ (fun z _ => (df z).continuousAt.continuousWithinAt)
    (fun z _ => (df z).hasDerivWithinAt) (fun z _ => (dp z).hasDerivWithinAt)
    (fun z _ => sub_nonneg.mpr (hμ z))
  rcases lt_trichotomy x y with h | rfl | h
  · have a := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h (df x)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at a
    unfold f p at a
    linarith
  · simp
  · have a := hc.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h (df x)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at a
    unfold f p at a
    linarith

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ}

def loss (A : Fin n → Columns ι E) (Ω : ℝ → ℝ) (d : Fin n → ℝ) (x : Columns ι E) :=
  (n : ℝ)⁻¹ * ∑ i, (Ω ⟪A i,x⟫_ℝ - d i * ⟪A i,x⟫_ℝ)

theorem remainder (A : Fin n → Columns ι E) (Ω g : ℝ → ℝ) (d : Fin n → ℝ)
    (x y : Columns ι E) :
    loss A Ω d y - loss A Ω d x - ⟪score A g d x,y-x⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i, (Ω ⟪A i,y⟫_ℝ - Ω ⟪A i,x⟫_ℝ -
        g ⟪A i,x⟫_ℝ * (⟪A i,y⟫_ℝ - ⟪A i,x⟫_ℝ)) := by
  unfold loss score
  rw [real_inner_smul_left,sum_inner, ← mul_sub, ← mul_sub,
    ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sub_right]
  ring

/-- Theorem 8 on the two-sided sensing event. The link bounds imply
the full loss remainder bounds on each joint column space. -/
theorem sensing_curvature (A : Fin n → Columns ι E) (Ω g dg : ℝ → ℝ)
    (d : Fin n → ℝ) (J : Submodule ℝ E) {μ L ω : ℝ}
    (hn : 0 < n) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hΩ : ∀ x, HasDerivAt Ω (g x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (bounds : ∀ x, μ ≤ dg x ∧ dg x ≤ L)
    (rip : ∀ v : Columns ι E, (∀ i, v i ∈ J) →
      (n : ℝ)*(1-ω)*‖v‖^2 ≤ ‖readings A v‖^2 ∧
      ‖readings A v‖^2 ≤ n*(1+ω)*‖v‖^2) :
    Restricted J (loss A Ω d) (score A g d) (μ*(1-ω)) (L*(1+ω)) := by
  intro x y hx hy
  rw [remainder]
  have hr := rip (y-x) fun i => J.sub_mem (hy i) (hx i)
  have he : ‖readings A (y-x)‖^2 = ∑ i, (⟪A i,y⟫_ℝ - ⟪A i,x⟫_ℝ)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl fun i _ => by
      change ‖⟪A i,y-x⟫_ℝ‖^2 = _
      rw [inner_sub_right,Real.norm_eq_abs,sq_abs]
  rw [he] at hr
  have hn' : 0 < (n : ℝ) := by positivity
  constructor
  · rw [le_inv_mul_iff₀ hn']
    refine le_trans ?_ (sum_le_sum (s := univ) fun i _ =>
      link_lower hΩ hg (fun z => (bounds z).1) ⟪A i,x⟫_ℝ ⟪A i,y⟫_ℝ)
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hr.1 hμ]
  · rw [inv_mul_le_iff₀ hn']
    have hu (a b : ℝ) : Ω b - Ω a - g a*(b-a) ≤ L/2*(b-a)^2 := by
      have h := link_lower (Ω := fun z => -Ω z) (g := fun z => -g z)
        (dg := fun z => -dg z) (μ := -L) (fun z => (hΩ z).neg)
        (fun z => (hg z).neg) (fun z => neg_le_neg (bounds z).2) a b
      linarith
    refine (sum_le_sum (s := univ) fun i _ => hu ⟪A i,x⟫_ℝ ⟪A i,y⟫_ℝ).trans ?_
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hr.2 hL]

end
end Papers.LowRank
