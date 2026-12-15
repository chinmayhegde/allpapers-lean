import Papers.Core
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Real Metric Module
open scoped ENNReal
namespace Papers.Ball
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Pack (b : ℝ) (N : ℕ) (s : Finset E) := (∀ x ∈ s, ‖x‖ ≤ b) ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → b/N ≤ dist x y

theorem pack_size {b : ℝ} {N : ℕ} (hb : 0 < b) (hn : 0 < N) {s : Finset E} (h : Pack b N s) :
    s.card ≤ (4*N) ^ finrank ℝ E := by
  classical
  by_cases hs : s.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  by_cases sub : Subsingleton E
  · letI := sub
    exact (Finset.card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)).trans
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
  letI := not_subsingleton_iff_nontrivial.mp sub
  have np : (1:ℝ) ≤ N := by exact_mod_cast hn
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let μ := (Measure.addHaar : Measure E)
  let r : ℝ := b / (2*N)
  have small : r ≤ b := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have twice : b/N = r+r := by unfold r; field_simp; ring
  let f (x : E) := ball x r
  have pair : (s : Set E).PairwiseDisjoint f := by
    intro u hu v hv ne
    apply Set.disjoint_left.mpr
    intro w a b
    have c := h.2 u hu v hv ne
    have d : dist w u < r := a
    have e : dist w v < r := b
    rw [dist_comm] at d
    rw [twice] at c
    linarith [dist_triangle u w v]
  have subset : (⋃ u ∈ s, f u) ⊆ ball (0:E) (2*b) := by
    intro w hw
    obtain ⟨u,hp⟩ := Set.mem_iUnion.mp hw
    obtain ⟨hu,a⟩ := Set.mem_iUnion.mp hp
    have d : dist w u < r := a
    have e := dist_triangle w u (0:E)
    rw [dist_zero_right u] at e
    exact mem_ball.mpr (by linarith [h.1 u hu])
  have q := measure_mono (μ := μ) subset
  rw [measure_biUnion_finset pair (fun _ _ => measurableSet_ball)] at q
  unfold f at q
  have eq (u : E) : μ (ball u r) = μ (ball (0:E) r) := by
    rw [Measure.addHaar_ball μ u (by unfold r; positivity : 0 ≤ r),Measure.addHaar_ball μ 0 (by unfold r; positivity : 0 ≤ r)]
  have big : μ (ball (0:E) (2*b)) = (↑((4*N) ^ finrank ℝ E : ℕ) : ℝ≥0∞)* μ (ball (0:E) r) := by
    rw [Measure.addHaar_ball μ 0 (by positivity : (0:ℝ) ≤ 2*b),
        Measure.addHaar_ball μ 0 (by unfold r; positivity : 0 ≤ r),← mul_assoc,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [← mul_pow,show 4*(N:ℝ)*r = 2*b by unfold r; field_simp; ring]
  rw [big,Finset.sum_congr rfl (fun u _ => eq u),Finset.sum_const,nsmul_eq_mul] at q
  have pos := measure_ball_pos μ (0:E) (show 0 < r by unfold r; positivity)
  exact_mod_cast (ENNReal.mul_le_mul_right pos.ne' measure_ball_lt_top.ne_top).mp q

theorem net (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b : ℝ} {N : ℕ} (hb : 0 ≤ b) (hn : 0 < N) :
    ∃ s : Finset E, s.card ≤ (4*N) ^ finrank ℝ E ∧ (∀ x ∈ s, ‖x‖ ≤ b) ∧
      ∀ x : E, ‖x‖ ≤ b → ∃ y ∈ s, dist x y ≤ b/N := by
  classical
  rcases hb.eq_or_lt with h|hb
  · subst b
    refine ⟨{0},?_,by simp,by simp⟩
    rw [Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let P := fun n => ∃ s : Finset E, Pack b N s ∧ s.card = n
  let M := (4*N) ^ finrank ℝ E
  have z : P 0 := ⟨∅,by simp [Pack]⟩
  obtain ⟨s,q,sz⟩ := Nat.findGreatest_spec (Nat.zero_le M) z
  refine ⟨s,pack_size hb hn q,q.1,fun x hx => ?_⟩
  by_contra no
  push_neg at no
  have fresh : x ∉ s := by
    intro a
    have h := no x a
    rw [dist_self] at h
    exact (not_lt.mpr (by positivity)) h
  have h : Pack b N (insert x s) := by
    refine ⟨?_,?_⟩
    · intro u hu; rcases Finset.mem_insert.mp hu with rfl|a
      · exact hx
      exact q.1 _ a
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl|a <;> rcases Finset.mem_insert.mp hv with rfl|c
    · contradiction
    · exact (no _ c).le
    · rw [dist_comm]; exact (no _ a).le
    exact q.2 _ a _ c ne
  have g := Nat.le_findGreatest (P := P) (pack_size hb hn h) ⟨_,h,rfl⟩
  rw [Finset.card_insert_of_not_mem fresh,sz] at g
  exact Nat.not_succ_le_self _ g
end
end Papers.Ball
