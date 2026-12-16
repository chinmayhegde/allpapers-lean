import Papers.MatrixQueries.Selection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real Finset
namespace Papers.MatrixQueries.Sign.Grid
noncomputable section
open scoped Classical

/-- Printed update on the scalar instance A = 0, F = {1,2}.
Every normalized sign sketch preserves absolute value exactly. -/
def printed : List ℝ → ℝ
  | [] => 0
  | b :: bs => if |b| < |printed bs| then b else printed bs

theorem outsider (bs : List ℝ) :
    printed bs = 0 ∧ printed bs ∉ ({1,2} : Finset ℝ) := by
  have h : printed bs = 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [printed,ih,abs_nonneg]
  exact ⟨h, by norm_num [h]⟩

theorem scalar_sketch {n : ℕ} (hn : 0 < n) (r : Fin n → Unit → Bool) (b : ℝ) :
    approx (fun (_ : Unit) (_ : Unit) => -b) r = |b| := by
  have e (j : Fin n) : (sign (r j ()) * b)^2 = b^2 := by
    cases h : r j () <;> simp [sign]
  unfold approx estimate
  simp only [sample,dot,Fintype.sum_unique,mul_neg,neg_sq,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  simp [Real.sqrt_sq_eq_abs]

theorem threshold_gap {ε : ℝ} (he : 0 < ε) :
    3+ε/6 < (1+ε/24)*(3+ε/24) := by nlinarith

/-- The printed L < R loop can discard every tested point, even
with exact errors and a valid bound at the last point. -/
theorem terminal_gap :
    let M := fun i : ℕ => (1+((1:ℝ)/2)/12)^i / 12
    let O := (1:ℝ)
    M 0 ≤ O ∧ O ≤ 12*M 0 ∧ M 60 < O ∧ O ≤ M 61 ∧
    (∀ i < 61, (3+(1/2:ℝ)/6)*M i < 10) ∧ O ≤ (3+(1/2:ℝ)/24)*M 61 := by
  intro M O
  have mono : StrictMono M := by
    intro i j ij
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) ij) (by norm_num)
  refine ⟨by norm_num [M,O],by norm_num [M,O],by norm_num [M,O],by norm_num [M,O],?_,?_⟩
  · intro i hi
    have h : M i ≤ M 61 := mono.monotone hi.le
    have : M 61 ≤ 2 := by norm_num [M]
    linarith
  · norm_num [O,M]

/-- Return the final index. A failed test advances the lower endpoint.
There is no comparison with a matrix outside the candidate family. -/
def locate (test : ℕ → Prop) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | t+1, l, r =>
      if l < r then
        let z := (l+r)/2
        if test z then locate test t l z else locate test t (z+1) r
      else r

inductive Trace (test : ℕ → Prop) : ℕ → ℕ → ℕ → ℕ → Prop
  | done (r) : Trace test r r r 1
  | yes {l r z i k} : l < r → z = (l+r)/2 → test z →
      Trace test l z i k → Trace test l r i (k+1)
  | no {l r z i k} : l < r → z = (l+r)/2 → ¬test z →
      Trace test (z+1) r i k → Trace test l r i (k+1)

variable {ε M O : ℝ} {R : ℕ}

def level (ε M : ℝ) (i : ℕ) := (1+ε/12)^i*M

theorem invariant (test : ℕ → Prop) (he : 0 < ε)
    (passes : ∀ i ≤ R, O ≤ level ε M i → test i)
    (t l r : ℕ) (lr : l ≤ r) (hr : r ≤ R) (width : r-l < 2^t)
    (lo : level ε M l ≤ (1+ε/12)*O) (hi : test r) :
    let i := locate test t l r
    i ≤ R ∧ test i ∧ level ε M i ≤ (1+ε/12)*O ∧
      ∃ k ≤ t+1, Trace test l r i k := by
  induction t generalizing l r with
  | zero =>
    have : l = r := by norm_num at width; omega
    subst l
    exact ⟨hr,hi,lo,1,le_rfl,.done _⟩
  | succ t ih =>
    rw [pow_succ] at width
    by_cases h : l < r
    · let z := (l+r)/2
      have hz : z ≤ R := by unfold z; omega
      by_cases p : test z
      · obtain ⟨a,b,c,k,d,f⟩ := ih l z (by unfold z; omega) hz (by unfold z; omega) lo p
        simp only [locate,if_pos h,show (l+r)/2 = z from rfl,if_pos p]
        exact ⟨a,b,c,k+1,by omega,.yes h rfl p f⟩
      · have lt : level ε M z < O := lt_of_not_ge fun u => p (passes z hz u)
        have next : level ε M (z+1) ≤ (1+ε/12)*O := by
          rw [level,pow_succ,mul_comm ((1+ε/12)^z),mul_assoc]
          exact mul_le_mul_of_nonneg_left lt.le (by positivity)
        obtain ⟨a,b,c,k,d,f⟩ := ih (z+1) r (by unfold z; omega) hr (by unfold z; omega) next hi
        simp only [locate,if_pos h,show (l+r)/2 = z from rfl,if_neg p]
        exact ⟨a,b,c,k+1,by omega,.no h rfl p f⟩
    · have : l = r := by omega
      subst l
      simp only [locate,if_neg h]
      exact ⟨hr,hi,lo,1,by omega,.done _⟩

end
end Papers.MatrixQueries.Sign.Grid
