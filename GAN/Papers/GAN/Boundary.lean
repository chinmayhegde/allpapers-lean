import Papers.Graph.Growth.IID

open MeasureTheory ProbabilityTheory Real Papers.Graph Papers.Graph.Normal
open scoped ENNReal
namespace Papers.GAN

/-- Conditioning on all but one Gaussian coordinate leaves at most two values. -/
theorem shell_null (m : ℕ) (a : ℝ) :
    standard (m+1) {z | ∑ i, (z i)^2 = a} = 0 := by
  let S : Set (ℝ × (Fin m → ℝ)) := {p | p.1^2 + (∑ i, (p.2 i)^2) = a}
  have hs : MeasurableSet S := by
    apply measurableSet_eq_fun _ measurable_const
    fun_prop
  have null : (gaussianReal 0 1).prod (standard m) S = 0 := by
    unfold standard
    rw [Measure.prod_apply_symm hs]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    apply Filter.Eventually.of_forall
    intro y
    let r := √(a-∑ i, (y i)^2)
    apply gaussianReal_absolutelyContinuous _ one_ne_zero
    apply measure_mono_null (t := ({r,-r} : Set ℝ))
    · intro x hx
      change x^2 + ∑ i, (y i)^2 = a at hx
      have he : r = |x| := by unfold r; rw [show a - ∑ i, (y i)^2 = x^2 by linarith,sqrt_sq_eq_abs]
      rcases le_total 0 x with h|h
      · exact Or.inl (he.trans (abs_of_nonneg h)).symm
      · exact Or.inr (show x = -r by rw [he,abs_of_nonpos h,neg_neg])
    exact ((Set.finite_singleton (-r)).insert r).measure_zero _
  have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m+1) => ℝ)
    (fun _ => gaussianReal 0 1) 0
  have e : {z : Fin (m+1) → ℝ | ∑ i, (z i)^2 = a} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0) ⁻¹' S := by
    ext z
    rw [Set.mem_setOf_eq,Fin.sum_univ_succ]
    rfl
  rw [e,standard,mp.measure_preimage hs.nullMeasurableSet]
  exact null

variable {V : Type} [Fintype V] {m : ℕ} {γ ρ : ℝ}

theorem one_secant (hn : 0 < m) (v : Vec V) (hv : v ≠ 0) (γ : ℝ) :
    iid V m {r | ‖matrix r v‖^2 = γ*‖v‖^2} = 0 := by
  let x := ‖v‖⁻¹ • v
  have h := norm_pos_iff.mpr hv
  have hx : ‖x‖ = 1 := by simp [x,norm_smul,abs_of_pos h,h.ne']
  obtain ⟨hm,law⟩ := iid_law V hn x hx
  have z : standard m {y | ∑ i, (y i)^2 = (m:ℝ)*γ} = 0 := by
    cases m with
    | zero => omega
    | succ n => exact shell_null _ _
  rw [← law,Measure.map_apply hm (measurableSet_eq_fun (by fun_prop) measurable_const)] at z
  refine measure_mono_null ?_ z
  intro r hr
  change ‖matrix r v‖^2 = γ*‖v‖^2 at hr
  change ∑ i, whiten (matrix r x) i ^ 2 = (m:ℝ)*γ
  rw [scaled]
  congr 1
  unfold x
  rw [map_smul,norm_smul,mul_pow,hr,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
  field_simp

/-- With the original operator-norm ordering and no slack, even a single
fixed pair of distinct outputs forces a probability-zero equality. -/
theorem zero_slack_obstruction (hn : 0 < m) {S : Set (Vec V)}
    {x y : Vec V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hρ : ρ^2 ≤ γ)
    {p q : ℝ≥0∞}
    (lo : iid V m {r | ¬∀ u ∈ S, ∀ v ∈ S, γ*‖u-v‖^2 ≤ ‖matrix r (u-v)‖^2} ≤ p)
    (hi : iid V m {r | ¬∀ v, ‖matrix r v‖ ≤ ρ*‖v‖} ≤ q) : 1 ≤ p+q := by
  let L := {r : Fin m → V → ℝ | ¬∀ u ∈ S, ∀ v ∈ S, γ*‖u-v‖^2 ≤ ‖matrix r (u-v)‖^2}
  let H := {r : Fin m → V → ℝ | ¬∀ v, ‖matrix r v‖ ≤ ρ*‖v‖}
  let E := {r : Fin m → V → ℝ | ‖matrix r (x-y)‖^2 = γ*‖x-y‖^2}
  have cover : Set.univ ⊆ (L ∪ H) ∪ E := by
    intro r _
    by_cases h : r ∈ L ∪ H
    · exact Or.inl h
    have a := not_not.mp (fun h' => h (Or.inl h') : ¬ r ∈ L)
    have b := not_not.mp (fun h' => h (Or.inr h') : ¬ r ∈ H)
    have t := pow_le_pow_left₀ (norm_nonneg _) (b (x-y)) 2
    rw [mul_pow] at t
    exact Or.inr (le_antisymm (t.trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))) (a x hx y hy))
  have z : iid V m E = 0 := one_secant hn _ (sub_ne_zero.mpr hne) _
  have u := (measure_mono (μ := iid V m) cover).trans (measure_union_le _ _)
  rw [measure_univ,z,add_zero] at u
  exact u.trans ((measure_union_le L H).trans (add_le_add lo hi))

end Papers.GAN
