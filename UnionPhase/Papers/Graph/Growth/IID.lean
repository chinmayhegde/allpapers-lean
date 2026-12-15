import Papers.Graph.Growth.Uniform
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Papers.Graph.Normal
noncomputable section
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

def matrix (r : Fin n → V → ℝ) : Vec V →ₗ[ℝ] Vec (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => dot x (r i) / √(n:ℝ)
  map_add' := by
    intro x y; ext i
    change dot (x+y) (r i) / _ = dot x (r i) / _ + dot y (r i) / _
    simp [dot,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' := by
    intro a x; ext i
    change dot (a • x) (r i) / _ = a * (dot x (r i) / _)
    simp [dot,Finset.mul_sum,mul_assoc,mul_div_assoc]
    rw [← Finset.mul_sum,mul_div_assoc]

theorem iid_law (V : Type) [Fintype V] (hn : 0 < n) :
    Gaussian (iid V n) matrix := by
  intro x hx
  have pos : 0 < √(n:ℝ) := by positivity
  have eq : (fun r : Fin n → V → ℝ => whiten (matrix r x)) =
      fun r i => dot x (r i) := by
    funext r i
    exact mul_div_cancel₀ _ pos.ne'
  rw [eq]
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

def multiplicity (d g k q ρ : ℕ) :=
  Code.bound d (202*g) (1206*k) q ρ * 40000^(202*g+1206*k) * 2

theorem sample_size {d g k q ρ : ℕ} {ε : ℝ} (he : 0 < ε)
    (size : 100000000 * log ((multiplicity d g k q ρ : ℝ)/ε) ≤ n) :
    failure d g k q ρ n ≤ ENNReal.ofReal ε := by
  let K := multiplicity d g k q ρ
  have h : (K:ℝ) ≤ exp (n*decay)*ε := by
    apply (div_le_iff₀ he).mp
    by_cases z : K = 0
    · simpa [z] using (exp_pos ((n:ℝ)*decay)).le
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    unfold K decay; linarith
  have r : (K:ℝ)*exp (n*(-decay)) ≤ ε := by
    rw [mul_neg,exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by rwa [mul_comm ε])
  apply le_trans _ (ENNReal.ofReal_le_ofReal r)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  unfold K multiplicity failure bound prob
  push_cast
  simp only [mul_assoc, Nat.cast_ofNat]; exact le_rfl
variable [DecidableEq V] {E : Type} [Fintype E] {z : Growth.Ends E V} {c : E → ℝ}
  {B ε : ℝ} {ρ q g k : ℕ} {f : Code.Table V ρ}

/-- An explicit sample threshold for the product Gaussian experiment.
The only random object is the array of independent standard normals. -/
theorem iid_recovery (hn : 0 < n) (he : 0 < ε)
    (size : 100000000 * log ((multiplicity (Fintype.card V) g k q ρ : ℝ)/ε) ≤ n)
    (ports : Code.Ports (Growth.network z c) f)
    (hq : 0 < q) (scale : 1206*B ≤ (1206*(k:ℝ)+202*g)*q)
    (hc : ∀ i, 0 ≤ c i) (hk : 0 < k) (hp : 0 < B) :
    iid V n {r | ¬ (∀ (x : Vec V) (e : Vec (Fin n)) (s : Finset V),
      WGM (Growth.network z c) g k B s → x ∈ coord s → 0 < ‖e‖ →
      let y := Growth.recover z hc g k hp (matrix r) (matrix r x+e) (iterations ‖x‖ ‖e‖)
      Targets (Growth.network z c) g k B y.1 ∧ y.1.card ≤ 5*(k+g) ∧ y.2 ∈ coord y.1 ∧
        ‖x-y.2‖ ≤ 441*‖e‖)} ≤ ENNReal.ofReal ε :=
  (theorem3 (iid_law V hn) ports hq scale hc hk hp).trans (sample_size he size)

end
end Papers.Graph.Normal
