import Papers.ModelCS.Ramp
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Nat.Choose.Bounds
open MeasureTheory Module Real Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.ModelCS
noncomputable section
open _root_.Tree
variable {V : Type} [Fintype V] {k n j : ℕ}

/-- The ambient wavelet tree can impose arbitrary extra depth restrictions.
Removing them only enlarges the count. A support is its ordered binary shape. -/
theorem tree_count {T : Finset (_root_.Tree Unit)} (size : ∀ t ∈ T, t.numNodes = k) :
    (k+1)*T.card ≤ 4^k := by
  have sub : T ⊆ treesOfNumNodesEq k := fun t ht => mem_treesOfNumNodesEq.mpr (size t ht)
  apply (Nat.mul_le_mul_left (k+1) (Finset.card_le_card sub)).trans
  rw [treesOfNumNodesEq_card_eq_catalan,succ_mul_catalan_eq_centralBinom]
  by_cases hk : k = 0
  · simp [hk]
  have h := Nat.choose_le_two_pow (2*k) k (by omega)
  rw [pow_mul] at h
  exact h.le

theorem tree_relaxed {T : Finset (_root_.Tree Unit)} (size : ∀ t ∈ T, t.numNodes = k) :
    (T.card:ℝ) ≤ (2*exp 1)^k/(k+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have b : ((k:ℝ)+1)*T.card ≤ 4^k := by exact_mod_cast tree_count size
  exact b.trans (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _)

/-- Residual blocks are differences of successive approximants. Repetitions
and the nesting constraint can only reduce the number of distinct supports. -/
theorem residual_count {A B : Finset (_root_.Tree Unit)}
    (ha : ∀ t ∈ A, t.numNodes = k*(j+1)) (hb : ∀ t ∈ B, t.numNodes = k*j)
    {I : Type} [DecidableEq I] (diff : _root_.Tree Unit × _root_.Tree Unit → I)
    (R : Finset I) (cover : ∀ x ∈ R, ∃ a ∈ A, ∃ b ∈ B, diff (a,b) = x) :
    (k*(j+1)+1)*(k*j+1)*R.card ≤ 4^(k*(2*j+1)) := by
  have sub : R ⊆ (A ×ˢ B).image diff := by
    intro x hx
    obtain ⟨a,u,b,v,e⟩ := cover x hx
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨u,v⟩,e⟩
  have c := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product] at c
  apply (Nat.mul_le_mul_left _ c).trans
  rw [show k*(2*j+1) = k*(j+1)+k*j by ring,pow_add]
  convert Nat.mul_le_mul (tree_count ha) (tree_count hb) using 1
  ring

def pairs (k j : ℕ) := treesOfNumNodesEq (k*(j+1)) ×ˢ treesOfNumNodesEq (k*j)

theorem pair_size (k j : ℕ) : (pairs k j).card ≤ 4^(k*(2*j+1)) := by
  have h (i : ℕ) : (treesOfNumNodesEq i).card ≤ 4^i :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)).trans (tree_count fun _ ht => mem_treesOfNumNodesEq.mp ht)
  rw [pairs,Finset.card_product,show k*(2*j+1) = k*(j+1)+k*j by ring,pow_add]
  exact Nat.mul_le_mul (h _) (h _)

/-- Proposition 3 for Gaussian matrices. The growth in the number of
possible pairs is absorbed by the j-dependent distortion. -/
theorem tree_ramp (hn : 0 < n) (levels : Finset ℕ) (first : ∀ j ∈ levels, 1 ≤ j)
    (S : ℕ → _root_.Tree Unit × _root_.Tree Unit → Submodule ℝ (Vec V))
    (dim : ∀ j ∈ levels, ∀ i ∈ pairs k j, finrank ℝ (S j i) ≤ k)
    {s δ ε : ℝ} (hs : 1/2 ≤ s) (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1)
    (size : 128 * (k*(3*log 4+log 40000)+log (2/ε)) / δ^2 ≤ n) :
    iid V n {r | ¬∀ j ∈ levels, ∀ i ∈ pairs k j, ∀ x ∈ S j i,
      ‖matrix r x‖ ≤ (j:ℝ)^s*(1+δ)*‖x‖} ≤ levels.card * ENNReal.ofReal ε := by
  let a := fun j : ℕ => (j:ℝ)^s*(1+δ)-1
  have low (j : ℕ) (hj : j ∈ levels) : √j * δ ≤ a j := by
    have f : 1 ≤ (j:ℝ) := by exact_mod_cast first j hj
    have p : 1 ≤ √(j:ℝ) := Real.one_le_sqrt.mpr f
    have b : √(j:ℝ) ≤ (j:ℝ)^s := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le f hs
    unfold a
    linarith only [p,mul_le_mul_of_nonneg_right b (show 0 ≤ 1+δ by positivity)]
  have pos (j : ℕ) (hj : j ∈ levels) : 0 < a j :=
    lt_of_lt_of_le (mul_pos (sqrt_pos.mpr (by exact_mod_cast first j hj : 0 < (j:ℝ))) hd) (low j hj)
  have q (j : ℕ) (hj : j ∈ levels) :
      128 * log (((pairs k j).card:ℝ)*40000^k*2/ε) / (a j)^2 ≤ n := by
    have hp := pos j hj
    rw [div_le_iff₀ (by positivity)]
    by_cases z : (pairs k j).card = 0
    · simp [z]; positivity
    have f : 1 ≤ (j:ℝ) := by exact_mod_cast first j hj
    have e : ((pairs k j).card:ℝ) ≤ 4^(k*(2*j+1)) := by exact_mod_cast pair_size k j
    have h := Real.log_le_log (by positivity) e
    rw [Real.log_pow] at h
    push_cast at h
    rw [show ((pairs k j).card:ℝ)*40000^k*2/ε =
          ((pairs k j).card:ℝ)*40000^k*(2/ε) by ring,
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    have m := (div_le_iff₀ (by positivity : 0 < δ^2)).mp size
    have t := pow_le_pow_left₀ (by positivity) (low j hj) 2
    rw [mul_pow,sq_sqrt (by positivity)] at t
    have d : 0 ≤ (k:ℝ)*(log 4 + log 40000)+log (2/ε) :=
      add_nonneg (mul_nonneg (by positivity) (add_nonneg (log_nonneg (by norm_num))
        (log_nonneg (by norm_num)))) (log_nonneg ((one_le_div he).mpr (by linarith)))
    have r := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) j)
    have u := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) n)
    have b := mul_nonneg (sub_nonneg.mpr f) d
    apply le_trans _ u
    rw [← mul_assoc,mul_comm (n : ℝ),mul_assoc]
    apply le_trans _ r
    ring_nf at h b ⊢
    linarith only [h,b]
  simpa only [a,add_sub_cancel] using ramp hn levels (pairs k) S dim a pos he q
end
end Papers.ModelCS
