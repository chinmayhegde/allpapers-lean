import Papers.MatrixQueries.Selection

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I]

theorem mixed (x y : V → ℝ) :
    av (fun r => dot univ x r ^ 2 * dot univ y r ^ 2) ≤
      3*energy univ x*energy univ y := by
  let X := energy univ x
  let Y := energy univ y
  have zero (z : V → ℝ) (h : 0 = energy univ z) (r) : dot univ z r = 0 := by
    apply sum_eq_zero
    intro j hj
    have t : z j ^ 2 ≤ energy univ z :=
      single_le_sum (f := fun k => z k ^ 2) (fun _ _ => sq_nonneg _) hj
    rw [show z j = 0 by nlinarith,mul_zero]
  rcases (energy_nn univ x).eq_or_lt with h|hx
  · simp [zero x h,← h,av_const]
  rcases (energy_nn univ y).eq_or_lt with h|hy
  · simp [zero y h,← h,av_const]
  have h (r) : 2*X*Y*(dot univ x r ^ 2 * dot univ y r ^ 2) ≤
      Y^2*dot univ x r ^ 4 + X^2*dot univ y r ^ 4 := by
    linarith only [sq_nonneg (Y*dot univ x r ^ 2-X*dot univ y r ^ 2)]
  have hh := av_mono h
  rw [av_mul,av_add,av_mul,av_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*X*Y by unfold X Y; positivity)
  unfold X Y at *
  linarith only [hh,mul_le_mul_of_nonneg_left (moments univ x).2 (sq_nonneg (energy univ y)),
    mul_le_mul_of_nonneg_left (moments univ y).2 (sq_nonneg (energy univ x))]

theorem sample_moments (A : I → V → ℝ) :
    av (sample A) = mass A ∧ av (fun r => sample A r ^ 2) ≤ 3*mass A ^ 2 := by
  constructor
  · unfold sample mass
    rw [av_sum univ (fun i r => dot univ (A i) r ^ 2)]
    exact sum_congr rfl fun i _ => (moments univ (A i)).1
  · unfold sample mass
    simp_rw [sq (∑ i, _),sum_mul_sum]
    rw [av_sum univ (fun i r => ∑ j, dot univ (A i) r ^ 2 * dot univ (A j) r ^ 2),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [av_sum univ (fun j r => dot univ (A i) r ^ 2 * dot univ (A j) r ^ 2),mul_sum]
    exact sum_le_sum fun j _ => by rw [← mul_assoc]; exact mixed _ _

abbrev Bits (I V : Type) := (V → Bool) × (I → Bool)

def bilinear (A : I → V → ℝ) (r : Bits I V) := dot univ (query A r.1) r.2

theorem bilinear_sub (A B : I → V → ℝ) (r : Bits I V) :
    bilinear (A-B) r = bilinear A r - bilinear B r := by
  simp [bilinear,query_sub,dot,mul_sub,sum_sub_distrib]

theorem bilinear_moments (A : I → V → ℝ) :
    av (fun r => bilinear A r ^ 2) = mass A ∧
    av (fun r => bilinear A r ^ 4) ≤ 9*mass A ^ 2 := by
  have h := sample_moments A
  constructor
  · rw [av_pair (fun r s => bilinear A (r,s) ^ 2)]
    unfold bilinear
    simp_rw [(moments univ _).1]
    exact h.1
  · rw [av_pair (fun r s => bilinear A (r,s) ^ 4)]
    refine (av_mono (fun r => (moments univ (query A r)).2)).trans ?_
    change av (fun r => 3*sample A r ^ 2) ≤ _
    rw [av_mul]
    linarith only [h.2]

/-- Equation (24) fails even for the all-ones 2 × 2 matrix. -/
theorem fourth_failure :
    let A := fun (_ _ : Bool) => (1 : ℝ)
    mass A ^ 2 = 16 ∧ av (fun r => bilinear A r ^ 4) = 64 ∧
      av (fun r => (bilinear A r ^ 2 - mass A)^2) = 48 := by
  intro A
  have e : mass A = 4 := by norm_num [A,mass,energy,Fintype.sum_bool]
  have hb (f : (Bool → Bool) → ℝ) :
      av f = (f (fun b => b.casesOn false false) + f (fun b => b.casesOn false true) +
        f (fun b => b.casesOn true false) + f (fun b => b.casesOn true true))/4 := by
    rw [← av_equiv (Equiv.boolArrowEquivProd Bool).symm f]
    simp [av,Fintype.sum_prod_type,Fintype.sum_bool,Equiv.boolArrowEquivProd]
    ring
  rw [e,av_pair (fun r s => bilinear A (r,s) ^ 4),
    av_pair (fun r s => (bilinear A (r,s) ^ 2 - 4)^2)]
  simp_rw [hb]
  norm_num [bilinear,dot,query,A,Fintype.sum_bool,sign]

end
end Papers.MatrixQueries.Sign
