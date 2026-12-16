import Papers.StructuredPhase.Selection

open Papers.Graph Papers.Graph.Normal Papers.Phase Finset
open scoped InnerProductSpace
noncomputable section
namespace Papers.StructuredPhase

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

def phaseDist (z x : Vec V) := min ‖z-x‖ ‖z-(-x)‖

/-- Rayleigh quotient of the selected weighted covariance on unit vectors. -/
def ray (r : Fin m → V → ℝ) (y : Vec (Fin m)) (v : Vec V) :=
  ∑ i, y i ^ 2 * dot v (r i) ^ 2

structure Leading (q : Vec V → ℝ) (T : Finset V) (v : Vec V) : Prop where
  mem : v ∈ coord T
  unit : ‖v‖ = 1
  best : ∀ w ∈ coord T, ‖w‖ = 1 → q w ≤ q v

theorem leading_exists (r : Fin m → V → ℝ) (y : Vec (Fin m)) {T : Finset V}
    (ht : T.Nonempty) : ∃ v, Leading (ray r y) T v := by
  let B := (coord T : Set (Vec V)) ∩ Metric.sphere 0 1
  have hc : IsCompact B := (isCompact_sphere (0 : Vec V) 1).inter_left (coord T).closed_of_finiteDimensional
  obtain ⟨i,hi⟩ := ht
  have hn : B.Nonempty := by
    refine ⟨EuclideanSpace.single i (1:ℝ),?_,by simp⟩
    intro j hj
    have ne : i ≠ j := fun e => hj (e ▸ hi)
    simp [EuclideanSpace.single_apply,ne,Ne.symm ne]
  have cont : Continuous (ray r y) := by unfold ray dot; fun_prop
  obtain ⟨v,⟨hv,hv'⟩,h⟩ := hc.exists_isMaxOn hn cont.continuousOn
  exact ⟨v,hv,by simpa using hv',fun w hw hw' => h ⟨hw,by simpa using hw'⟩⟩

def Accurate (q : Vec V → ℝ) (x : Vec V) (T : Finset V) (a : ℝ) :=
  ∀ w ∈ coord T, ‖w‖ = 1 → |q w - (‖x‖^2 + 2*⟪x,w⟫_ℝ^2)| ≤ a

variable {x v : Vec V} {T : Finset V} {q : Vec V → ℝ} {a b : ℝ}

theorem alignment (lead : Leading q T v) (spec : Accurate q x T a) :
    ‖mask T x‖^2 ≤ ⟪x,v⟫_ℝ^2 + a := by
  have h := spec v lead.mem lead.unit
  by_cases hz : mask T x = 0
  · rw [hz,norm_zero]
    nlinarith [sq_nonneg ⟪x,v⟫_ℝ,(abs_nonneg _).trans h]
  let z := mask T x
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  have hw : w ∈ coord T := (coord T).smul_mem _ (restrict_mem _ _)
  have unit : ‖w‖ = 1 := by simp [w,norm_smul,hp.ne']
  have eq : ⟪x,w⟫_ℝ = ‖mask T x‖ := by
    rw [← pairing T x w hw]
    change ⟪z,‖z‖⁻¹ • z⟫_ℝ = ‖z‖
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp.ne']
  have lo := (abs_le.mp (spec w hw unit)).1
  rw [eq] at lo
  linarith only [lo,(abs_le.mp h).2,lead.best w hw unit]

omit [DecidableEq V] in
theorem scaled_error (unit : ‖v‖ = 1) (orient : 0 ≤ ⟪x,v⟫_ℝ)
    {φ : ℝ} (hp : 0 ≤ φ) :
    ‖φ • v-x‖^2 ≤ 2*|φ^2-‖x‖^2| + 8*(‖x‖^2-⟪x,v⟫_ℝ^2) := by
  have h := sq_triangle (φ • v) (‖x‖ • v) x
  rw [← sub_smul,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,
    norm_sub_sq_real (‖x‖ • v) x,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),
    unit,mul_one,real_inner_smul_left,real_inner_comm] at h
  have c := real_inner_le_norm x v
  rw [unit,mul_one] at c
  have d : (φ-‖x‖)^2 ≤ |φ^2-‖x‖^2| := by
    rcases le_total φ ‖x‖ with ht|ht
    · linarith only [neg_le_abs (φ^2-‖x‖^2),mul_nonneg hp (sub_nonneg.mpr ht)]
    · linarith only [le_abs_self (φ^2-‖x‖^2),mul_nonneg (norm_nonneg x) (sub_nonneg.mpr ht)]
  linarith only [h,d,mul_nonneg orient (sub_nonneg.mpr c),
    mul_nonneg (sub_nonneg.mpr c) (add_nonneg (norm_nonneg x) orient)]

theorem spectral (lead : Leading q T v) (spec : Accurate q x T a)
    (loss : ‖x‖^2 - ‖mask T x‖^2 ≤ b) {φ : ℝ} (hp : 0 ≤ φ) :
    phaseDist (φ • v) x ^ 2 ≤ 2*|φ^2-‖x‖^2| + 8*(b+a) := by
  have h := alignment lead spec
  unfold phaseDist
  rcases le_total 0 ⟪x,v⟫_ℝ with pos|neg
  · apply (pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2).trans
    linarith only [scaled_error lead.unit pos hp,h,loss]
  apply (pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2).trans
  have e := scaled_error (x := -x) lead.unit (by rw [inner_neg_left]; exact neg_nonneg.mpr neg) hp
  rw [inner_neg_left,neg_sq,norm_neg] at e
  linarith only [e,h,loss]

end Papers.StructuredPhase
