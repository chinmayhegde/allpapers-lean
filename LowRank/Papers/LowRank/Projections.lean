import Papers.LowRank.Moments
import Mathlib.Analysis.InnerProductSpace.PiL2
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Papers.LowRank.Normal
noncomputable section
abbrev Vec (ι : Type) := EuclideanSpace ℝ ι
variable {V : Type} [Fintype V] {n : ℕ}

def rowLaw (V : Type) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance row_probability : IsProbabilityMeasure (rowLaw V) := by
  unfold rowLaw; infer_instance

def dot (x : Vec V) (r : V → ℝ) := ∑ i, x i * r i

theorem char_row (x : Vec V) (hx : ‖x‖ = 1) (t : ℝ) :
    charFun ((rowLaw V).map (dot x)) t = charFun (gaussianReal 0 1) t := by
  have m : Measurable (dot x) := by unfold dot; fun_prop
  rw [charFun_apply_real,integral_map m.aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop)]
  let f (i : V) (v : ℝ) := Complex.exp ((↑(t*x i):ℂ)*↑v*Complex.I)
  have prod (r : V → ℝ) :
      Complex.exp ((t:ℂ)*↑(dot x r)*Complex.I) = ∏ i, f i (r i) := by
    unfold f dot
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [prod]
  have eq : (∫ r, ∏ i, f i (r i) ∂rowLaw V) =
      ∏ i, charFun (gaussianReal 0 1) (t*x i) := by
    simp_rw [charFun_apply_real]
    letI : MeasureSpace ℝ := ⟨gaussianReal 0 1⟩
    haveI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite (gaussianReal 0 1))
    exact integral_fintype_prod_eq_prod (E := fun _ => ℝ) V f
  rw [eq]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  have r : (∑ i, x i ^ 2) = 1 := by
    have z := PiLp.norm_sq_eq_of_L2 _ x
    simpa [hx,Real.norm_eq_abs] using z.symm
  have q : (∑ i, (x i : ℂ)^2) = 1 := by exact_mod_cast r
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,NNReal.coe_one,
    Complex.ofReal_one,one_mul,Complex.ofReal_mul,mul_pow]
  rw [Finset.sum_neg_distrib,← Finset.sum_div,← Finset.mul_sum,q,mul_one]

theorem row_normal (x : Vec V) (hx : ‖x‖ = 1) :
    (rowLaw V).map (dot x) = gaussianReal 0 1 :=
  Measure.ext_of_charFun (funext (char_row x hx))

def iid (V : Type) [Fintype V] (n : ℕ) : Measure (Fin n → V → ℝ) :=
  Measure.pi fun _ => rowLaw V

instance iid_probability : IsProbabilityMeasure (iid V n) := by
  constructor; simp [iid,Measure.pi_univ]

theorem projections (x : Vec V) (hx : ‖x‖ = 1) :
    Measurable (fun (r : Fin n → V → ℝ) i => dot x (r i)) ∧
    (iid V n).map (fun r i => dot x (r i)) = standard n := by
  have meas : Measurable (fun (r : Fin n → V → ℝ) i => dot x (r i)) := by
    unfold dot; fun_prop
  refine ⟨meas,?_⟩
  unfold standard
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply meas (MeasurableSet.univ_pi hs)]
  have same : (fun (r : Fin n → V → ℝ) i => dot x (r i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => dot x ⁻¹' s i) := by ext; simp
  rw [same,iid,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Measure.map_apply (show Measurable (dot x) by unfold dot; fun_prop) (hs i),row_normal x hx]

end
end Papers.LowRank.Normal
