import Papers.Graph.Growth.Gaussian
import Papers.Graph.Growth.Net
import Papers.Graph.Growth.Recovery
import Papers.Graph.Sampling

open MeasureTheory Real Module
open scoped ENNReal
namespace Papers.Graph.Normal
noncomputable section
variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {n : ℕ}
  {μ : Measure Ω} {A : Ω → Vec V →ₗ[ℝ] Vec (Fin n)}

def whiten (y : Vec (Fin n)) (i : Fin n) := √(n:ℝ)*y i

/-- Projection law of independent N(0,1/n) rows. No independence
between projections in different directions is required. -/
def Gaussian (μ : Measure Ω) (A : Ω → Vec V →ₗ[ℝ] Vec (Fin n)) :=
  ∀ x : Vec V, ‖x‖ = 1 →
    Measurable (fun ω => whiten (A ω x)) ∧
    μ.map (fun ω => whiten (A ω x)) = standard n

theorem scaled (v : Vec (Fin n)) : (∑ i, whiten v i ^ 2) = n * ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  simp [whiten,mul_pow,Real.sq_sqrt,Real.norm_eq_abs]

theorem one_point (gauss : Gaussian μ A) (x : Vec V) (hx : ‖x‖ = 1) :
    μ {ω | ¬Good (A ω x)} ≤ 2*prob n := by
  obtain ⟨m,law⟩ := gauss x hx
  let tail := fun (t c : ℝ) => {ω | 1 ≤ test t c (whiten (A ω x))}
  have b (t c : ℝ) (ht : t < 1/2) (h : moment t c ≤ exp (-decay)) : μ (tail t c) ≤ prob n := by
    have z := chernoff (n := n) ht h
    have ms : Measurable (test (n := n) t c) := by unfold test; fun_prop
    rw [← law,Measure.map_apply m (measurableSet_le measurable_const ms)] at z
    exact z
  rw [two_mul]
  apply le_trans _ ((measure_union_le _ _).trans
    (add_le_add (b 0.0001 1.0005 (by norm_num) upper_const)
      (b (-0.0001) 0.9995 (by norm_num) lower_const)))
  apply measure_mono
  intro ω bad
  change ¬ (0.9995 ≤ ‖A ω x‖^2 ∧ ‖A ω x‖^2 ≤ 1.0005) at bad
  rcases not_and_or.mp bad with h|h
  · right
    change 1 ≤ test _ _ _
    rw [test,scaled,Real.one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)))
  left
  change 1 ≤ test _ _ _
  rw [test,scaled,Real.one_le_exp_iff]
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)))

variable [DecidableEq V]

theorem dimension (s : Finset V) : finrank ℝ (coord s) ≤ s.card := by
  let f : coord s →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v i => v.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro u v eq
    apply Subtype.ext
    ext i
    by_cases h : i ∈ s
    · exact congrFun eq ⟨i,h⟩
    exact (u.property i h).trans (v.property i h).symm
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

omit [DecidableEq V] in
theorem net_rip {s : Submodule ℝ (Vec V)} {T : Finset (s)}
    (cover : ∀ x : s, ‖x‖ = 1 → ∃ y ∈ T, dist x y < 1/10000)
    (M : Vec V →ₗ[ℝ] Vec (Fin n)) (ok : ∀ y ∈ T, Good (M y)) :
    RIP M (s) 0.001 := by
  intro u hu
  by_cases eq : u = 0
  · simp [eq]
  have pos := norm_pos_iff.mpr eq
  let v : s := ⟨u,hu⟩
  have one : ‖‖u‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ pos.ne'
  obtain ⟨a,b⟩ := unit_bound (M.comp (s).subtype) cover ok _ one
  change 0.999 ≤ ‖M (‖u‖⁻¹ • u)‖^2 at a
  change ‖M (‖u‖⁻¹ • u)‖^2 ≤ 1.001 at b
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
      le_inv_mul_iff₀ (by positivity)] at a
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
      inv_mul_le_iff₀ (by positivity)] at b
  constructor <;> linarith

def bound (r n : ℕ) := (↑(40000 ^ r : ℕ) : ℝ≥0∞)*(2*prob n)

omit [DecidableEq V] in
theorem subspace (gauss : Gaussian μ A) (s : Submodule ℝ (Vec V)) {r : ℕ} (size : finrank ℝ s ≤ r) :
    μ {ω | ¬ RIP (A ω) (s) 0.001} ≤ bound r n := by
  classical
  obtain ⟨T,num,unit,cover⟩ := net (s)
  let fail := fun y : s => {ω | ¬ Good (A ω y)}
  refine le_trans (b := μ (⋃ y ∈ T, fail y)) ?_ ?_
  · apply measure_mono
    intro ω bad
    by_contra no
    apply bad
    apply net_rip cover
    intro y hy
    by_contra a
    exact no (Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,a⟩⟩)
  apply (measure_biUnion_finset_le (μ := μ) T fail).trans
  apply le_trans (b := ∑ _y ∈ T, 2*prob n)
  · exact Finset.sum_le_sum fun y hy => one_point gauss y.val (unit y hy)
  rw [Finset.sum_const,nsmul_eq_mul]
  have sz : T.card ≤ 40000 ^ r := num.trans (Nat.pow_le_pow_right (by decide) size)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by simp)

theorem fixed_space (gauss : Gaussian μ A) (s : Finset V) {r : ℕ} (size : s.card ≤ r) :
    μ {ω | ¬ RIP (A ω) (coord s) 0.001} ≤ bound r n :=
  subspace gauss _ ((dimension s).trans size)

variable {E : Type} [Fintype E] {z : Growth.Ends E V} {c : E → ℝ} {B : ℝ}
  {ρ q g k : ℕ} {f : Code.Table V ρ}

def failure (d g k q ρ n : ℕ) :=
  (Code.bound d (202*g) (1206*k) q ρ : ℝ≥0∞)*bound (202*g+1206*k) n

omit [Fintype E] in
theorem uniform (gauss : Gaussian μ A) (ports : Code.Ports (Growth.network z c) f)
    (hq : 0 < q) (scale : 1206*B ≤ (1206*(k:ℝ)+202*g)*q) :
    μ {ω | ¬UnionRIP (A ω) (WGM (Growth.network z c) g k B)
      (Targets (Growth.network z c) g k B) (Heads (Growth.network z c) g k B)} ≤
      failure (Fintype.card V) g k q ρ n :=
  sampling μ A (Growth.symmetric z c) ports hq scale _ (fun S sz => fixed_space gauss S sz)

/-- Gaussian uniform noisy recovery using the growing and pruning
decoder. Failure is bounded simultaneously over all model signals
and all nonzero perturbations. -/
theorem theorem3 (gauss : Gaussian μ A) (ports : Code.Ports (Growth.network z c) f)
    (hq : 0 < q) (scale : 1206*B ≤ (1206*(k:ℝ)+202*g)*q)
    (hc : ∀ i, 0 ≤ c i) (hk : 0 < k) (hp : 0 < B) :
    μ {ω | ¬ (∀ (x : Vec V) (e : Vec (Fin n)) (s : Finset V),
      WGM (Growth.network z c) g k B s → x ∈ coord s → 0 < ‖e‖ →
      let y := Growth.recover z hc g k hp (A ω) (A ω x+e) (iterations ‖x‖ ‖e‖)
      Targets (Growth.network z c) g k B y.1 ∧ y.1.card ≤ 5*(k+g) ∧ y.2 ∈ coord y.1 ∧
        ‖x-y.2‖ ≤ 441*‖e‖)} ≤ failure (Fintype.card V) g k q ρ n := by
  apply le_trans _ (uniform gauss ports hq scale)
  apply measure_mono
  intro ω bad rip
  exact bad fun x e _ hs hx he => Growth.recovery hc hk hp (A ω) x e hs hx rip he

end
end Papers.Graph.Normal
