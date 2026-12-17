import Papers.MatrixQueries.Uniform

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V]

def sign (b : Bool) : ℝ := if b then 1 else -1

def dot (S : Finset V) (x : V → ℝ) (r : V → Bool) := ∑ i ∈ S, sign (r i)*x i

def energy (S : Finset V) (x : V → ℝ) := ∑ i ∈ S, x i ^ 2

omit [Fintype V] in
theorem energy_nn (S : Finset V) (x : V → ℝ) : 0 ≤ energy S x :=
  sum_nonneg fun _ _ => sq_nonneg _

variable [DecidableEq V]

def flip (i : V) : (V → Bool) ≃ (V → Bool) where
  toFun r j := if j = i then !(r j) else r j
  invFun r j := if j = i then !(r j) else r j
  left_inv r := by funext j; by_cases h : j = i <;> simp [h]
  right_inv r := by funext j; by_cases h : j = i <;> simp [h]

theorem condition_bit {S : Finset V} {i : V} (hi : i ∉ S) (x : V → ℝ) (f : ℝ → ℝ) :
    av (fun r => f (dot (insert i S) x r)) =
      av (fun r => (f (dot S x r + x i) + f (dot S x r - x i))/2) := by
  let g := fun r => f (dot (insert i S) x r)
  have h (r) : (f (dot S x r + x i) + f (dot S x r - x i))/2 =
      (1/2)*(g r + g (flip i r)) := by
    have e : dot S x (flip i r) = dot S x r := by
      apply sum_congr rfl
      intro j hj
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simp [flip,h]
    have a (u) : dot (insert i S) x u = sign (u i)*x i + dot S x u :=
      sum_insert hi
    unfold g
    rw [a,a,e]
    cases h : r i <;> simp [flip,h,sign,sub_eq_add_neg,add_comm] <;> ring
  simp_rw [h]
  rw [av_mul,av_add,av_equiv (flip i) g]
  change av g = _
  ring

theorem moments (S : Finset V) (x : V → ℝ) :
    av (fun r => dot S x r ^ 2) = energy S x ∧
    av (fun r => dot S x r ^ 4) ≤ 3 * energy S x ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [dot,energy,av_const]
  | @insert i S hi ih =>
    have e : energy (insert i S) x = x i ^ 2 + energy S x := sum_insert hi
    have a (z : ℝ) : ((z+x i)^2+(z-x i)^2)/2 = z^2+x i^2 := by ring
    have b (z : ℝ) : ((z+x i)^4+(z-x i)^4)/2 = z^4+6*x i^2*z^2+x i^4 := by ring
    rw [condition_bit hi x (fun z => z^2),condition_bit hi x (fun z => z^4),e]
    simp_rw [a,b]
    rw [av_add,av_const,ih.1,av_add,av_const,av_add,av_mul,ih.1]
    exact ⟨add_comm _ _,by linarith only [ih.2,sq_nonneg (x i ^ 2)]⟩

end
end Papers.MatrixQueries.Sign
