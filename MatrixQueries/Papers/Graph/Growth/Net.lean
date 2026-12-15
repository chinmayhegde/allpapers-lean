import Papers.Ball
import Papers.Graph.Boost
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Real Metric Module
open scoped ENNReal
namespace Papers.Graph.Normal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Pack (s : Finset E) := (∀ x ∈ s, ‖x‖ = 1) ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/10000 ≤ dist x y

theorem pack_size {s : Finset E} (h : Pack s) :
    s.card ≤ 40000 ^ finrank ℝ E := by
  have q : Ball.Pack 1 10000 s := by
    refine ⟨fun x hx => (h.1 x hx).le,?_⟩
    norm_num
    exact h.2
  exact Ball.pack_size (by norm_num) (by decide) q

theorem net (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 40000 ^ finrank ℝ E ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y < 1/10000 := by
  classical
  let P := fun n => ∃ s : Finset E, Pack s ∧ s.card = n
  let N := 40000 ^ finrank ℝ E
  have z : P 0 := ⟨∅,by simp [Pack]⟩
  obtain ⟨s,q,sz⟩ := Nat.findGreatest_spec (Nat.zero_le N) z
  refine ⟨s,pack_size q,q.1,fun x hx => ?_⟩
  by_contra no
  push_neg at no
  have fresh : x ∉ s := by intro a; have := no x a; norm_num at this
  have h : Pack (insert x s) := by
    refine ⟨?_,?_⟩
    · intro u hu; rcases Finset.mem_insert.mp hu with rfl|b
      · exact hx
      exact q.1 u b
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl|a <;> rcases Finset.mem_insert.mp hv with rfl|b
    · contradiction
    · exact no _ b
    · rw [dist_comm]; exact no _ a
    exact q.2 u a v b ne
  have a := Nat.le_findGreatest (P := P) (pack_size h) ⟨_,h,rfl⟩
  rw [Finset.card_insert_of_not_mem fresh,sz] at a
  exact Nat.not_succ_le_self _ a

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
def Good (x : F) := 0.9995 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 1.0005

theorem unit_bound (A : E →ₗ[ℝ] F) {s : Finset E}
    (cover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y < 1/10000)
    (test : ∀ y ∈ s, Good (A y)) (u : E) (hu : ‖u‖ = 1) :
    0.999 ≤ ‖A u‖^2 ∧ ‖A u‖^2 ≤ 1.001 := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have ne : (sphere (0:E) 1).Nonempty := ⟨u,by simp [hu]⟩
  obtain ⟨z,hz,max⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn ne
    A.continuous_of_finiteDimensional.norm.continuousOn
  have z1 : ‖z‖ = 1 := by simpa using hz
  have op (v : E) : ‖A v‖ ≤ ‖v‖*‖A z‖ := by
    by_cases eq : v = 0
    · simp [eq]
    have hv := norm_pos_iff.mpr eq
    have q := max (show ‖v‖⁻¹ • v ∈ sphere (0:E) 1 by simp [norm_smul,Real.norm_eq_abs,hv.ne'])
    change ‖A (‖v‖⁻¹ • v)‖ ≤ ‖A z‖ at q
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at q
    exact (inv_mul_le_iff₀ hv).mp q
  have near (v : E) (hv : ‖v‖ = 1) :
      0.9997 - ‖A z‖/10000 ≤ ‖A v‖ ∧ ‖A v‖ ≤ 1.0003 + ‖A z‖/10000 := by
    obtain ⟨y,hy,q⟩ := cover v hv
    obtain ⟨lo,hi⟩ := test y hy
    have a : 0.9997 ≤ ‖A y‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
    have b : ‖A y‖ ≤ 1.0003 := le_of_sq_le_sq (by linarith) (by norm_num)
    rw [dist_eq_norm] at q
    have c := (op (v-y)).trans (mul_le_mul_of_nonneg_right q.le (norm_nonneg _))
    rw [map_sub] at c
    have r := abs_le.mp ((abs_norm_sub_norm_le (A v) (A y)).trans c)
    constructor <;> linarith
  have b := (near z z1).2
  have w := near u hu
  constructor
  · nlinarith [show (0.99955:ℝ) ≤ ‖A u‖ by linarith]
  · nlinarith [show ‖A u‖ ≤ 1.00045 by linarith,norm_nonneg (A u)]

end
end Papers.Graph.Normal
