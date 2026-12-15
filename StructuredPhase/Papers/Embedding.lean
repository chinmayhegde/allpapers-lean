import Papers.Graph.Growth.IID
open MeasureTheory Module Real Metric Papers.Graph Papers.Graph.Normal
open scoped ENNReal InnerProductSpace
namespace Papers.Embedding
noncomputable section

/-- A signed tilt handles both tails. The quadratic term in the exponential's
lower bound can be discarded even for the negative tilt. -/
theorem tilt {a : ℝ} (lo : -1 ≤ a) (hi : a ≤ 1) :
    moment (a/16) (1+a) ≤ exp (-(a^2/32)) := by
  apply moment_le_rate (by linarith) (by nlinarith [sq_nonneg a])
  have h := mul_nonneg (show 0 ≤ 1/2-a/16 by linarith)
    (sq_nonneg (a/16*(1+a)-a^2/32))
  linarith only [h,sq_nonneg a,mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg a)]

variable {V I : Type} [Fintype V] {n : ℕ} {a : ℝ}
def rate (n : ℕ) (a : ℝ) := ENNReal.ofReal (exp (n * (-(a^2/32))))

theorem direction (hn : 0 < n) (x : Vec V) (hx : ‖x‖ = 1)
    {t c b : ℝ} (ht : t < 1/2) (hm : moment t c ≤ exp (-b)) :
    iid V n {r | 0 ≤ t*(‖matrix r x‖^2-c)} ≤ ENNReal.ofReal (exp (n*(-b))) := by
  obtain ⟨m,law⟩ := iid_law V hn x hx
  have z := chernoff_rate (n := n) ht hm
  have ms : Measurable (test (n := n) t c) := by unfold test; fun_prop
  rw [← law,Measure.map_apply m (measurableSet_le measurable_const ms)] at z
  apply le_trans _ z
  apply measure_mono
  intro r h
  change 1 ≤ test t c (whiten (matrix r x))
  rw [test,scaled,Real.one_le_exp_iff,← mul_sub,mul_left_comm]
  exact mul_nonneg (by positivity) h

theorem chi (hn : 0 < n) (ha : 0 < a) (hb : a ≤ 1) (x : Vec V) (hx : ‖x‖ = 1) :
    iid V n {r | a < |‖matrix r x‖^2-1|} ≤ 2*rate n a := by
  have upper := direction hn x hx (by linarith) (tilt (by linarith) hb)
  have lower := direction hn x hx (by linarith) (tilt (a := -a) (by linarith) (by linarith))
  rw [neg_sq] at lower
  rw [two_mul]
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add upper lower))
  apply measure_mono
  intro r bad
  change a < |‖matrix r x‖^2-1| at bad
  rcases lt_abs.mp bad with hi|lo
  · left; exact mul_nonneg (by positivity) (show 0 ≤ ‖matrix r x‖^2-(1+a) by linarith)
  right
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
    (show ‖matrix r x‖^2-(1+ -a) ≤ 0 by linarith)

section Transfer
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]

/-- A constant mesh suffices at arbitrarily small distortion. Maximize
the quadratic defect, then polarize on z+y and z-y. -/
theorem transfer (A : E →ₗ[ℝ] F) {T : Finset E}
    (unit : ∀ y ∈ T, ‖y‖ = 1)
    (cover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ T, dist x y < 1/10000)
    (ok : ∀ y ∈ T, |‖A y‖^2-1| ≤ a/2) (u : E) :
    (1-a)*‖u‖^2 ≤ ‖A u‖^2 ∧ ‖A u‖^2 ≤ (1+a)*‖u‖^2 := by
  by_cases hu : u = 0
  · simp [hu]
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let f := fun x => |‖A x‖^2-1|
  have ne : (sphere (0:E) 1).Nonempty :=
    ⟨‖u‖⁻¹ • u,by simp [norm_smul,Real.norm_eq_abs,(norm_pos_iff.mpr hu).ne']⟩
  have fc : Continuous f := ((A.continuous_of_finiteDimensional.norm.pow 2).sub continuous_const).abs
  obtain ⟨z,hz,mx⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn ne fc.continuousOn
  have z1 : ‖z‖ = 1 := by simpa using hz
  let D := f z
  have dp : 0 ≤ D := abs_nonneg _
  have rip : RIP A ⊤ D := by
    intro v _
    by_cases hv : v = 0
    · simp [hv]
    have pos := norm_pos_iff.mpr hv
    have q := mx (show ‖v‖⁻¹ • v ∈ sphere (0:E) 1 by simp [norm_smul,Real.norm_eq_abs,pos.ne'])
    change |‖A (‖v‖⁻¹ • v)‖^2-1| ≤ D at q
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
        inv_mul_eq_div,abs_le,le_sub_iff_add_le,le_div_iff₀ (by positivity),
        sub_le_iff_le_add,div_le_iff₀ (by positivity)] at q
    constructor <;> linarith
  obtain ⟨y,hy,d⟩ := cover z z1
  have y1 := unit y hy
  rw [dist_eq_norm] at d
  have plus : ‖z+y‖ ≤ 2 := by linarith [norm_add_le z y]
  have c (v : E) (hv : ‖v‖ ≤ 1/10000) :
      ⟪v,z+y⟫_ℝ - ⟪A v,A (z+y)⟫_ℝ ≤ D/5000 := by
    apply (rip.cross (u := v) (v := z+y) Submodule.mem_top Submodule.mem_top).trans
    have p := mul_le_mul hv plus (norm_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left p dp]
  have p := c (z-y) d.le
  have q := c (-(z-y)) (by rw [norm_neg]; exact d.le)
  rw [map_neg,inner_neg_left,inner_neg_left] at q
  simp only [map_sub,map_add,inner_sub_left,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_comm y z,real_inner_comm (A y) (A z),y1,z1] at p q
  have le : D ≤ a := by
    have l : D ≤ D/5000 + a/2 := by
      change |‖A z‖^2-1| ≤ _
      have h := abs_le.mp (ok y hy)
      rw [abs_le]; constructor <;> linarith
    linarith
  have r := rip u Submodule.mem_top
  constructor <;> linarith [mul_le_mul_of_nonneg_right le (sq_nonneg ‖u‖)]
end Transfer

/-- A finite union bound, allowing a different failure rate per event.
Outer measure avoids a measurability assumption on the final specification. -/
theorem combine {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Finset I) (test : I → Ω → Prop) (cost : I → ℝ≥0∞)
    (h : ∀ i ∈ P, μ {r | ¬test i r} ≤ cost i)
    {goal : Ω → Prop} (f : ∀ r, (∀ i ∈ P, test i r) → goal r) :
    μ {r | ¬goal r} ≤ ∑ i ∈ P, cost i := by
  let fail := fun i => {r | ¬test i r}
  apply le_trans _ ((measure_biUnion_finset_le (μ := μ) P fail).trans (Finset.sum_le_sum h))
  apply measure_mono
  intro r bad
  by_contra no
  apply bad
  apply f
  intro i hi
  by_contra miss
  exact no (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,miss⟩⟩)

def risk (n k : ℕ) (a : ℝ) := (↑(40000^k : ℕ) : ℝ≥0∞)*(2*rate n (a/2))

theorem ose (hn : 0 < n) (ha : 0 < a) (hb : a ≤ 2)
    (S : Submodule ℝ (Vec V)) {k : ℕ} (dim : finrank ℝ S ≤ k) :
    iid V n {r | ¬RIP (matrix r) S a} ≤ risk n k a := by
  obtain ⟨T,num,unit,cover⟩ := net S
  let test := fun (y : S) (r : Fin n → V → ℝ) => |‖matrix r y‖^2-1| ≤ a/2
  have h : ∀ y ∈ T, iid V n {r | ¬test y r} ≤ 2*rate n (a/2) := by
    intro y hy
    simpa only [test,not_le] using chi hn (show 0 < a/2 by positivity) (by linarith)
      y.val (unit y hy)
  apply le_trans (combine T test (fun _ => 2*rate n (a/2)) h ?_)
  · rw [Finset.sum_const,nsmul_eq_mul]
    have sz := num.trans (Nat.pow_le_pow_right (by decide : 0 < 40000) dim)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by simp)
  intro r ok u hu
  exact transfer ((matrix r).comp S.subtype) unit cover ok (⟨u,hu⟩ : S)

variable {k : ℕ}
theorem family (hn : 0 < n) (ha : 0 < a) (hb : a ≤ 2)
    (P : Finset I) (S : I → Submodule ℝ (Vec V)) (dim : ∀ i ∈ P, finrank ℝ (S i) ≤ k) :
    iid V n {r | ¬∀ i ∈ P, RIP (matrix r) (S i) a} ≤ P.card * risk n k a := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    combine (μ := iid V n) P (fun i r => RIP (matrix r) (S i) a) (fun _ => risk n k a)
      (fun i hi => ose hn ha hb _ (dim i hi))
      (goal := fun r => ∀ i ∈ P, RIP (matrix r) (S i) a) (fun _ h => h)

def REC {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →ₗ[ℝ] F) (S : Set E) (a : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, (1-a)*‖x-y‖^2 ≤ ‖A (x-y)‖^2 ∧ ‖A (x-y)‖^2 ≤ (1+a)*‖x-y‖^2

/-- The two points may lie in different linear regions. -/
theorem secants (hn : 0 < n) (ha : 0 < a) (hb : a ≤ 2)
    (P : Finset I) (S : I → Submodule ℝ (Vec V)) (dim : ∀ i ∈ P, finrank ℝ (S i) ≤ k)
    {X : Set (Vec V)} (cover : ∀ x ∈ X, ∃ i ∈ P, x ∈ S i) :
    iid V n {r | ¬REC (matrix r) X a} ≤ (P.card:ℝ≥0∞)^2 * risk n (2*k) a := by
  have sz : ∀ p ∈ P ×ˢ P, finrank ℝ (S p.1 ⊔ S p.2 : Submodule ℝ (Vec V)) ≤ 2*k := by
    intro p hp
    obtain ⟨u,v⟩ := Finset.mem_product.mp hp
    have := Submodule.finrank_sup_add_finrank_inf_eq (S p.1) (S p.2)
    have := dim _ u
    have := dim _ v
    omega
  have h := family hn ha hb (P ×ˢ P) (fun p => S p.1 ⊔ S p.2) sz
  rw [Finset.card_product,Nat.cast_mul,← sq] at h
  apply le_trans _ h
  apply measure_mono
  intro r bad good
  apply bad
  intro x hx y hy
  obtain ⟨i,hi,u⟩ := cover x hx
  obtain ⟨j,hj,v⟩ := cover y hy
  exact good (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩) (x-y)
    (Submodule.sub_mem _ (Submodule.mem_sup_left u) (Submodule.mem_sup_right v))

/-- Explicit sufficient sample count, including a union bound over m subspaces. -/
theorem threshold {m : ℕ} {ε : ℝ} (he : 0 < ε) (ha : 0 < a)
    (size : 128 * log ((m:ℝ)*40000^k*2 / ε) / a^2 ≤ n) :
    m * risk n k a ≤ ENNReal.ofReal ε := by
  by_cases hm : m = 0
  · simp [hm]
  have pos : 0 < (m:ℝ)*40000^k*2 / ε := by positivity
  have s := (div_le_iff₀ (by positivity : 0 < a^2)).mp size
  have q := (Real.log_le_iff_le_exp pos).mp
    (show log ((m:ℝ)*40000^k*2 / ε) ≤ n*(a/2)^2/32 by linarith)
  have b := (div_le_iff₀ he).mp q
  have c : (m:ℝ)*40000^k*(2*exp (n*(-((a/2)^2/32)))) ≤ ε := by
    rw [show (n:ℝ)*(-((a/2)^2/32)) = -(n*(a/2)^2/32) by ring,exp_neg,
      ← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [b]
  have e := ENNReal.ofReal_le_ofReal c
  simp only [ENNReal.ofReal_mul,ENNReal.ofReal_natCast,ENNReal.ofReal_pow,
    ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat,risk,rate,mul_assoc] at e ⊢
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at e
  exact e
end
end Papers.Embedding
