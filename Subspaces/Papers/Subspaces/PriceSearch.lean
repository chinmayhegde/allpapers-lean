import Papers.Subspaces.Plans
import Papers.Subspaces.Density

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

variable {x : Graph.Vec (Fin n × Fin n)} {O : ℝ → Plan n} {α τ : ℝ} {k : ℕ}

def cheap (α : ℝ) (O : ℝ → Plan n) (t : ℝ) := O (α*t)

theorem quote_bound (ho : PriceOracle x α O) (ha : 1 ≤ α)
    (w : Plan n) (hw : w.cost ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    value x w - t*(α*k) ≤ value x (cheap α O t) - t*(cheap α O t).cost := by
  have a : 0 < α := by linarith
  have h := ho (α*t) (by positivity) w
  rw [mul_div_cancel_left₀ _ a.ne'] at h
  refine le_trans ?_ h
  have b : (w.cost:ℝ) ≤ k := by exact_mod_cast hw
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg a.le ht)]

def narrow (Q : ℝ → Plan n) (cap : ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0,l,u => (l,u)
  | j+1,l,u =>
    let p := (l+u)/2
    if cap < (Q p).cost then narrow Q cap j p u else narrow Q cap j l p

theorem narrow_spec (Q : ℝ → Plan n) (j : ℕ) {l u cap : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ u) (big : cap < (Q l).cost) (small : ((Q u).cost:ℝ) ≤ cap) :
    let b := narrow Q cap j l u
    0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ cap < (Q b.1).cost ∧ ((Q b.2).cost:ℝ) ≤ cap ∧
      (b.2-b.1)*2^j = u-l := by
  induction j generalizing l u with
  | zero => exact ⟨hl,hu,big,small,by simp [narrow]⟩
  | succ j ih =>
    simp only [narrow]
    split
    next h =>
      obtain ⟨a,b,c,d,e⟩ := ih (by linarith) (by linarith) h small
      exact ⟨a,b,c,d,by rw [pow_succ,← mul_assoc,e]; ring⟩
    next h =>
      obtain ⟨a,b,c,d,e⟩ := ih hl (by linarith) big (le_of_not_gt h)
      exact ⟨a,b,c,d,by rw [pow_succ,← mul_assoc,e]; ring⟩

def rounds (n : ℕ) (τ : ℝ) := ⌈Real.log (2*(n:ℝ)*n/τ)/Real.log 2⌉₊

theorem resolution (hn : 0 < n) (ht : 0 < τ) :
    2*(n:ℝ)*n ≤ 2^(rounds n τ)*τ := by
  rw [← div_le_iff₀ ht,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    ← div_le_iff₀ (Real.log_pos (by norm_num))]
  exact Nat.le_ceil _

theorem right_ok (ho : PriceOracle x α O) (hn : 0 < n) (hx : x ≠ 0)
    (ha : 1 ≤ α) (ht : 0 < τ) (hu : τ < 1) (hk : 0 < k) :
    ((cheap α O (‖x‖^2/(α*k))).cost:ℝ) ≤ 2*(α*k)/τ := by
  let A : ℝ := α*k
  let u := ‖x‖^2/A
  have a : 0 < α := by linarith
  have hp : 0 < A := by unfold A; positivity
  have up : 0 < u := by unfold u; positivity
  have e : u*A = ‖x‖^2 := div_mul_cancel₀ _ hp.ne'
  have z := quote_bound ho ha (plain hn) hk up.le
  have p : 0 ≤ value x (plain hn) := sq_nonneg _
  have q : value x (cheap α O u) ≤ ‖x‖^2 := mass_max _ _
  have bound : ((cheap α O u).cost:ℝ) ≤ 2*A := by
    apply le_of_mul_le_mul_left _ up
    change value x (plain hn) - u*A ≤ value x (cheap α O u) - u*(cheap α O u).cost at z
    linarith
  exact bound.trans (le_div_iff₀ ht |>.mpr (mul_le_of_le_one_right (by positivity) hu.le))

end
end Papers.Subspaces.Grid
