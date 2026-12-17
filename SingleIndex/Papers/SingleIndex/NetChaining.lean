import Papers.SingleIndex.Products
import Papers.SingleIndex.ProcessMetric

/-! Conditional chaining for the joint link and weight process. The law here
is the sign law with the design held fixed. No bound on the size of the
uncovered class is assumed. -/
open Real MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Papers.SingleIndex
variable {I Ω T U W : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : I → Ω → ℝ}

theorem sign_peak_meas (hf : ∀ i, Fair μ (ξ i)) (v : T → I → ℝ) :
    AEMeasurable (peak (fun x => signs ξ (v x))) μ := by
  classical
  let b (ω : Ω) (i : I) : Bool := if ξ i ω = 1 then true else false
  let g (s : I → Bool) := ⨆ x, |∑ i, v x i * (if s i then (1:ℝ) else -1)|
  have hm : Measurable b := measurable_pi_lambda _ (fun i =>
    Measurable.ite ((hf i).meas (measurableSet_singleton (1:ℝ))) measurable_const measurable_const)
  refine ((Measurable.of_discrete (f := g)).comp hm).aemeasurable.congr ?_
  have he : ∀ᵐ ω ∂μ, ∀ i, ξ i ω = 1 ∨ ξ i ω = -1 :=
    ae_all_iff.mpr (fun i => (hf i).signs)
  filter_upwards [he] with ω h
  have eq (i : I) : (if b ω i then (1:ℝ) else -1) = ξ i ω := by
    rcases h i with hi|hi <;> norm_num [b,hi]
  simp only [Function.comp_apply,g,eq,peak,signs]

variable [IsProbabilityMeasure μ] [Nonempty U] [Nonempty W] [Nonempty T]

theorem net_transfer (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (D : Space U) (hi : Integrable D.H) (v : U → I → ℝ) (a : U) (ha : ∀ i, v a i = 0)
    (hd : ∀ x y, √(∑ i, (v x i - v y i)^2) ≤ D.d x y)
    (z : T → I → ℝ) {Δ : ℝ} (net : ∀ x, ∃ y, ∑ i, |z x i - v y i| ≤ Δ) :
    Integrable (peak (fun x => signs ξ (z x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (z x)) ω ∂μ) ≤ 328*D.J + Δ := by
  let P (w : Ω) := peak (fun x => signs ξ (v x)) w
  let Q (w : Ω) := peak (fun x => signs ξ (z x)) w
  obtain ⟨hiP,hP⟩ := bernoulli_dudley D hi hf ind v a ha hd
  have h (ω : Ω) (y : U) : |signs ξ (v y) ω| ≤ P ω := by
    refine le_ciSup (f := fun t => |signs ξ (v t) ω|) ?_ y
    refine ⟨16*D.J * ∑ i, |ξ i ω|, ?_⟩
    rintro _ ⟨x,rfl⟩
    have he := sign_continuity (ξ := ξ) v hd ω x a
    rw [show signs ξ (v a) ω = 0 by simp [signs,ha], sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right (D.dist_le_J hi x a)
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  have hq (ω : Ω) : 0 ≤ Q ω := by
    by_cases hb : BddAbove (range fun t => |signs ξ (z t) ω|)
    · exact (abs_nonneg _).trans (le_ciSup hb (Classical.arbitrary T))
    exact (Real.iSup_of_not_bddAbove hb).ge
  have hm : Q ≤ᵐ[μ] (fun ω => P ω + Δ) := by
    have he : ∀ᵐ ω ∂μ, ∀ i, ξ i ω = 1 ∨ ξ i ω = -1 :=
      ae_all_iff.mpr (fun i => (hf i).signs)
    filter_upwards [he] with ω hω
    apply ciSup_le
    intro x
    obtain ⟨y,hy⟩ := net x
    have ht : |signs ξ (z x) ω - signs ξ (v y) ω| ≤ Δ := by
      unfold signs
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hy)
      intro i _
      rw [← sub_mul,abs_mul,show |ξ i ω| = 1 by rcases hω i with he|he <;> simp [he],mul_one]
    linarith [h ω y,abs_sub_abs_le_abs_sub (signs ξ (z x) ω) (signs ξ (v y) ω)]
  have hp' : Integrable (fun ω => P ω + Δ) μ := hiP.add (integrable_const _)
  have hq' : Integrable Q μ := hp'.mono' (sign_peak_meas hf z).aestronglyMeasurable
    (hm.mono fun ω he => by rw [Real.norm_eq_abs,abs_of_nonneg (hq ω)]; exact he)
  refine ⟨hq', (integral_mono_ae hq' hp' hm).trans ?_⟩
  unfold P
  rw [integral_add hiP (integrable_const _),integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul]
  exact add_le_add hP le_rfl

/-- Conditional entropy step of Lemma 21. Link and weight coordinates can be
pairs. The residual is controlled in ℓ₁ and both increments in ℓ₂. -/
theorem lemma21_conditional (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (D : Space U) (E : Space W) (hi : Integrable D.H) (hj : Integrable E.H)
    (v : U → W → I → ℝ) (a : U × W) (ha : ∀ i, v a.1 a.2 i = 0)
    (links : ∀ x y w, √(∑ i, (v x w i - v y w i)^2) ≤ D.d x y)
    (weights : ∀ x r s, √(∑ i, (v x r i - v x s i)^2) ≤ E.d r s)
    (z : T → I → ℝ) {Δ : ℝ} (net : ∀ x, ∃ y w, ∑ i, |z x i - v y w i| ≤ Δ) :
    Integrable (peak (fun x => signs ξ (z x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (z x)) ω ∂μ) ≤ 656*(D.J + E.J) + Δ := by
  have hv (x y : U × W) : √(∑ i, (v x.1 x.2 i - v y.1 y.2 i)^2) ≤ (D.tensor E).d x y := by
    have h := dist_triangle (Process.vec (v x.1 x.2))
      (Process.vec (v y.1 x.2)) (Process.vec (v y.1 y.2))
    simp only [dist_eq_norm, Process.norm_formula, PiLp.sub_apply, Process.vec_apply] at h
    exact h.trans (add_le_add (links _ _ _) (weights _ _ _))
  obtain ⟨hit,ht⟩ := D.lemma17 E hi hj
  obtain ⟨hiP,hP⟩ := net_transfer hf ind (D.tensor E) hit (fun x => v x.1 x.2) a ha hv z
    (Δ := Δ) (fun x => by obtain ⟨y,w,h⟩ := net x; exact ⟨(y,w),h⟩)
  exact ⟨hiP,by linarith⟩

end Papers.SingleIndex
