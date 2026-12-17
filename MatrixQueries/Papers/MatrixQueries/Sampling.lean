import Papers.MatrixQueries.Reuse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical

theorem choose_decay {m n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : m ≤ n) (frac : (m : ℝ) ≤ p*n) (k : ℕ) :
    (m.choose k : ℝ) ≤ p^k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : m < k+1
    · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero]; positivity
    have hk : k ≤ m := by omega
    have a : ((m-k : ℕ) : ℝ) ≤ p*((n-k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk,Nat.cast_sub (hk.trans hm)]
      linarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℝ) k)]
    apply le_of_mul_le_mul_right _ (show 0 < ((k+1 : ℕ) : ℝ) by positivity)
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq,
      Nat.choose_succ_right_eq,Nat.cast_mul,Nat.cast_mul,pow_succ]
    refine (mul_le_mul ih a (by positivity) (by positivity)).trans_eq ?_
    ring

variable {J : Type} [DecidableEq J]

/-- Equation (14) at a fixed history. Uniform sampling of a k-subset
gives the exact hypergeometric miss probability. -/
theorem miss_exact (C H : Finset J) (k : ℕ) :
    prob (fun R : ↥(C.powersetCard k) => Disjoint (R : Finset J) H) =
      ((C \ H).card.choose k : ℝ) / C.card.choose k := by
  have eq : (C.powersetCard k).filter (fun R => Disjoint R H) = (C \ H).powersetCard k := by
    ext R
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨hr,hk⟩,hd⟩
      exact ⟨fun i hi => mem_sdiff.mpr ⟨hr hi,disjoint_left.mp hd hi⟩,hk⟩
    · rintro ⟨hr,hk⟩
      exact ⟨⟨fun i hi => (mem_sdiff.mp (hr hi)).1,hk⟩,
        disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hr hi)).2⟩
  unfold prob av
  rw [Fintype.card_coe,card_powersetCard]
  congr 1
  have e := sum_attach (C.powersetCard k) (fun R => bit (Disjoint R H))
  rw [attach_eq_univ] at e
  rw [e]
  calc
    _ = ∑ _R ∈ (C.powersetCard k).filter (fun R => Disjoint R H), (1:ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun R _ => by by_cases h : Disjoint R H <;> simp [bit,h]
    _ = _ := by rw [eq,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]

/-- The bound retains the requested q in the exponent even if all
candidates are sampled. The current set must still contain a candidate. -/
theorem miss (C H : Finset J) (hC : C.Nonempty) (sub : H ⊆ C)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (large : a*C.card ≤ (H.card : ℝ)) (q : ℕ) :
    prob (fun R : ↥(C.powersetCard (min q C.card)) => Disjoint (R : Finset J) H) ≤
      exp (-(q*a)) := by
  rw [miss_exact]
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC
  have h := card_le_card sub
  rw [card_sdiff sub]
  rcases le_total q C.card with hq | hq
  · rw [min_eq_left hq,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hq :
        0 < (C.card.choose q : ℝ))]
    have hf : ((C.card-H.card : ℕ) : ℝ) ≤ (1-a)*C.card := by
      rw [Nat.cast_sub h]
      linarith
    refine (choose_decay (sub_nonneg.mpr ha') (by linarith) (Nat.sub_le _ _) hf q).trans ?_
    rw [← mul_neg,exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (by linarith [add_one_le_exp (-a)]) q) (by positivity)
  · have hh : 0 < H.card := by exact_mod_cast (mul_pos ha hc).trans_le large
    rw [min_eq_right hq,Nat.choose_eq_zero_of_lt (show C.card-H.card < C.card by omega),
      Nat.cast_zero,zero_div]
    exact (exp_pos _).le

end
end Papers.MatrixQueries.Sign
