import Papers.MatrixQueries.Sketch
import Mathlib.Data.Complex.ExponentialBounds

open MeasureTheory Real Finset Papers.Graph Papers.Graph.Normal
open scoped ENNReal
namespace Papers.MatrixQueries.Coarse
noncomputable section
variable {V I J : Type} [Fintype V] [Fintype I]

theorem moment_two {t : ℝ} (h : t < 1/2) (c : ℝ) :
    moment t c ^ 2 = exp (-2*t*c)/(1-2*t) := by
  have a : 0 < 1/2-t := by linarith
  have b : 0 < 1-2*t := by linarith
  rw [moment,mul_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq,← exp_add,show -(t*c) + -(t*c) = -2*t*c by ring]
  field_simp
  ring

theorem tails {k : ℝ} (hk : 1 ≤ k) :
    moment (-3*k) (1/(6*k)) ^ 2 + moment (2/5) (6*k) ^ 2 ≤ 0.499/k := by
  have pos : 0 < k := by linarith
  have low : moment (-3*k) (1/(6*k)) ^ 2 ≤ 0.454/k := by
    rw [moment_two (by linarith),show -2*(-3*k)*(1/(6*k)) = 1 by field_simp; ring,
      div_le_div_iff₀ (by linarith) pos]
    nlinarith [exp_one_lt_d9]
  have aux : 112 ≤ exp (24/5) := by
    have h : 2.718 * 1.2 ≤ exp (1+1/5) := by
      rw [exp_add]
      exact mul_le_mul (by linarith [exp_one_gt_d9]) (by linarith [add_one_le_exp (1/5)])
        (by norm_num) (exp_pos _).le
    have p := pow_le_pow_left₀ (by norm_num) h 4
    rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(1+1/5) = 24/5 by norm_num] at p
    linarith
  have high : moment (2/5) (6*k) ^ 2 ≤ 0.045/k := by
    have g : 112*k ≤ exp (24/5*k) := by
      rw [show 24/5*k = 24/5+(24/5*k-24/5) by ring,exp_add]
      exact mul_le_mul aux (by linarith [add_one_le_exp (24/5*k-24/5)]) pos.le (exp_pos _).le
    rw [moment_two (by norm_num),show -2*(2/5)*(6*k) = -(24/5*k) by ring,exp_neg]
    rw [div_le_div_iff₀ (by norm_num) pos,inv_mul_le_iff₀ (by positivity)]
    linarith
  exact (add_le_add low high).trans_eq (by ring)

/-- Two Gaussian columns. A weaker constant than Claim 3 suffices for
the exact scaling in Algorithm 3 because the joint miss rate is below half. -/
theorem coarse {k : ℝ} (hk : 1 ≤ k) (C : I → Vec V) :
    iid V 2 {r | ¬(1/(6*k)*frob C ≤ score r C ∧ score r C ≤ 6*k*frob C)} ≤
    ENNReal.ofReal (0.499/k) := by
  have a := tilted_tail (by decide : 0 < 2) C (-3*k) (1/(6*k)) (by linarith)
  have b := tilted_tail (by decide : 0 < 2) C (2/5) (6*k) (by norm_num)
  apply le_trans _ ((measure_union_le _ _).trans ((add_le_add a b).trans ?_))
  · apply measure_mono
    intro r bad
    rcases not_and_or.mp bad with h|h
    · exact Or.inl (mul_pos_of_neg_of_neg (by linarith : -3*k < 0) (sub_neg.mpr (not_le.mp h)))
    · exact Or.inr (mul_pos (by norm_num : (0:ℝ) < 2/5) (sub_pos.mpr (not_le.mp h)))
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (tails hk)

variable {P : Finset J}
def trial (C : J → I → Vec V) (hp : P.Nonempty) (r : Fin 2 → V → ℝ) :=
  √(6*P.card) * P.inf' hp (fun j => √(score r (C j)))

theorem single (C : J → I → Vec V) (hp : P.Nonempty) :
    let O := P.inf' hp (fun j => √(frob (C j)))
    iid V 2 {r | ¬(O ≤ trial C hp r ∧ trial C hp r ≤ 6*P.card*O)} ≤
      ENNReal.ofReal 0.499 := by
  intro O
  have hk : 1 ≤ (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have pk : 0 < (P.card:ℝ) := by linarith
  have u := Papers.Embedding.combine P
    (fun j r => 1/(6*P.card)*frob (C j) ≤ score r (C j) ∧
      score r (C j) ≤ 6*P.card*frob (C j))
    (fun _ => ENNReal.ofReal (0.499/P.card))
    (fun j _ => coarse hk (C j))
    (goal := fun r => O ≤ trial C hp r ∧ trial C hp r ≤ 6*P.card*O)
  refine le_trans (u ?_) ?_
  · intro r h
    obtain ⟨j,hj,ej⟩ := exists_mem_eq_inf' hp (fun j => √(score r (C j)))
    obtain ⟨i,hi,ei⟩ := exists_mem_eq_inf' hp (fun i => √(frob (C i)))
    unfold trial
    constructor
    · rw [ej,← sqrt_mul (by positivity)]
      apply le_trans (inf'_le _ hj)
      apply sqrt_le_sqrt
      have l := (h j hj).1
      rw [one_div,inv_mul_le_iff₀ (by positivity)] at l
      exact l
    · change _ ≤ _ * P.inf' hp (fun i => √(frob (C i)))
      rw [ei]
      refine (mul_le_mul_of_nonneg_left ((inf'_le _ hi).trans (sqrt_le_sqrt (h i hi).2))
        (by positivity : (0:ℝ) ≤ √(6*P.card))).trans_eq ?_
      rw [sqrt_mul (by positivity : (0:ℝ) ≤ 6*P.card),← mul_assoc,mul_self_sqrt (by positivity)]
  · rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      mul_div_cancel₀ _ pk.ne']

end
end Papers.MatrixQueries.Coarse
