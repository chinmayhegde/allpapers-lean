import Papers.SingleIndex.Symmetry
import Papers.SingleIndex.Conditional
import Mathlib.MeasureTheory.Constructions.Pi

/-! Match the finite product in the symmetrization step with the independent
fair signs required by the metric argument. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Papers.SingleIndex.Symmetry
open Sampling

def coin : Measure Bool := (2:ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin,Measure.count_apply_finite]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def cube (m : ℕ) := Measure.pi fun _ : Fin m => coin

instance (m : ℕ) : IsProbabilityMeasure (cube m) := by unfold cube; infer_instance

variable {m : ℕ}

def bit (i : Fin m) (b : Fin m → Bool) := b i
def spin (i : Fin m) (b : Fin m → Bool) := ε (bit i b)

theorem marginal_cube (i : Fin m) : (cube m).map (bit i) = coin := by
  ext S hS
  let t (j : Fin m) := if j = i then S else Set.univ
  have he : bit i ⁻¹' S = Set.univ.pi t := by
    ext b
    simp only [mem_preimage,bit,mem_univ_pi,t]
    constructor
    · intro h j; split
      · subst j; exact h
      exact mem_univ _
    intro h
    simpa using h i
  rw [Measure.map_apply (show Measurable (bit i) from measurable_pi_apply i) hS,he,cube,Measure.pi_pi,Finset.prod_eq_single i]
  · simp [t]
  · intro j _ h; simp only [t,if_neg h, measure_univ]
  simp

theorem independent : iIndepFun (spin (m := m)) (cube m) := by
  have h : iIndepFun (bit (m := m)) (cube m) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
    change (cube m).map id = Measure.pi (fun i => (cube m).map (bit i))
    simp only [Measure.map_id,marginal_cube]
    rfl
  exact h.comp (fun _ => ε) (fun _ => measurable_of_finite _)

theorem symmetric (i : Fin m) : Fair (cube m) (spin i) := by
  refine ⟨measurable_of_finite _,Filter.Eventually.of_forall fun b => ?_,?_⟩
  · cases h : bit i b <;> simp [spin,h,ε]
  have he : {b | spin i b = 1} = bit i ⁻¹' {true} := by
    ext b; cases h : bit i b <;> norm_num [spin,h,ε]
  rw [he,measureReal_def,← Measure.map_apply (show Measurable (bit i) from measurable_pi_apply _)
    (measurableSet_singleton _),marginal_cube]
  simp [coin,one_div]

theorem singleton (b : Fin m → Bool) : (cube m).real {b} = mass fair b := by
  rw [measureReal_def,cube,← Set.univ_pi_singleton b,Measure.pi_pi]
  simp [mass,coin,fair,one_div]

variable {I W : Type} [Fintype I] [Nonempty W] {p : I → ℝ} {f : W → I → ℝ} {M : ℝ}

def process (f : W → I → ℝ) (s : Sample m I) :=
  peak (fun w => signs spin (fun j => f w (s j)))

/-- First-moment transfer from conditional bounds on all sign processes
to a uniform two-sided deviation over the original random sample. -/
theorem transfer (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ w i, |f w i| ≤ M) (C : Sample m I → ℝ)
    (h : ∀ s, Integrable (process f s) (cube m) ∧
      (∫ b, process f s b ∂cube m) ≤ C s) :
    ∑ s : Sample m I, mass p s * deviation p f s ≤ 2 * ∑ s, mass p s * C s := by
  have h' := lemma18 hp ht hf (l := 1) (by decide) m
  simp only [pow_one] at h'
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  have he (b : Fin m → Bool) : process f s b = rad f s b := by
    unfold process peak signs rad signed spin bit
    simp only [mul_comm]
  have hi := (h s).2
  rw [integral_fintype _ (h s).1] at hi
  simp only [singleton,he,smul_eq_mul] at hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (Finset.prod_nonneg (fun _ _ => hp _)))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

end Papers.SingleIndex.Symmetry
