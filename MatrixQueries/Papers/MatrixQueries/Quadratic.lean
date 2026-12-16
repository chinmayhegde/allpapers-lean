import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.MatrixQueries.Bits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I]

theorem step_exp (z x t : ℝ) :
    (exp (t*(z+x)^2)+exp (t*(z-x)^2))/2 ≤
      exp (t*x^2)*exp ((t+2*t^2*x^2)*z^2) := by
  calc
    _ = exp (t*x^2+t*z^2)*cosh (2*t*x*z) := by
      rw [Real.cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add]
      ring_nf
    _ ≤ exp (t*x^2+t*z^2)*exp ((2*t*x*z)^2/2) :=
      mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

/-- Integrate out signs in any order. The tilt rises by at most
8 t² times the energy removed, including when the initial tilt is negative. -/
theorem tilt_bound (x : V → ℝ) (S : Finset V) {D t : ℝ}
    (small : 8*t^2*D ≤ |t|) (cap : energy S x ≤ D)
    (u : ℝ) (lo : t ≤ u) (hi : u ≤ t+8*t^2*(D-energy S x)) :
    av (fun r => exp (u*dot S x r ^ 2)) ≤ exp ((t+8*t^2*D)*energy S x) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty => simp [energy,dot,av_const]
  | @insert i S h ih =>
    have e : energy (insert i S) x = x i^2 + energy S x := sum_insert h
    rw [e] at cap hi ⊢
    have hup : u ≤ t+8*t^2*D := by
      linarith only [hi, mul_nonneg (sq_nonneg t) (energy_nn S x),
        mul_nonneg (sq_nonneg t) (sq_nonneg (x i))]
    have hu : u^2 ≤ 4*t^2 := by
      have h' : |u| ≤ 2*|t| := abs_le.mpr
        ⟨by linarith [neg_le_abs t,abs_nonneg t],by linarith [le_abs_self t]⟩
      have h'' := pow_le_pow_left₀ (abs_nonneg _) h' 2
      rwa [sq_abs,mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at h''
    have recu := ih (by linarith [sq_nonneg (x i)]) (u+2*u^2*x i^2)
      (by linarith [show 0 ≤ 2*u^2*x i^2 by positivity])
      (by linarith only [hi,mul_le_mul_of_nonneg_right hu (sq_nonneg (x i))])
    rw [condition_bit h x (fun z => exp (u*z^2)),mul_add (t+8*t^2*D),exp_add]
    refine (av_mono fun r => step_exp (dot S x r) (x i) u).trans ?_
    rw [av_mul]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hup (sq_nonneg _)))
      recu (div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)) (exp_pos _).le

def mass (C : I → V → ℝ) := ∑ i, energy univ (C i)

def sample (C : I → V → ℝ) (r : V → Bool) := ∑ i, dot univ (C i) r ^ 2

theorem mass_nn (C : I → V → ℝ) : 0 ≤ mass C := sum_nonneg fun _ _ => energy_nn _ _

theorem mass_zero (C : I → V → ℝ) (h : mass C = 0) : ∀ i j, C i j = 0 := by
  intro i j
  have ha : energy univ (C i) ≤ mass C :=
    single_le_sum (f := fun k => energy univ (C k)) (fun _ _ => energy_nn _ _) (mem_univ i)
  have hb : C i j ^ 2 ≤ energy univ (C i) :=
    single_le_sum (f := fun k => C i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  nlinarith

theorem sample_mgf (C : I → V → ℝ) {a : ℝ} (ha : |a| ≤ 1) (hp : 0 < mass C) :
    av (fun r => exp (a/16*(sample C r / mass C - (1+a)))) ≤ exp (-(a^2)/32) := by
  let w := fun i => energy univ (C i)/mass C
  let f := fun i r => a/16*(dot univ (C i) r ^ 2 / energy univ (C i) - (1+a))
  have hw (i : I) (_ : i ∈ univ) : 0 ≤ w i := div_nonneg (energy_nn _ _) hp.le
  have ht : ∑ i, w i = 1 := by unfold w; rw [← sum_div]; exact div_self hp.ne'
  have row (i) : av (fun r => w i*exp (f i r)) ≤ w i * exp (-(a^2)/32) := by
    rw [av_mul]
    rcases (energy_nn univ (C i)).eq_or_lt with hz | h
    · simp [w,← hz]
    apply mul_le_mul_of_nonneg_left _ (hw i (mem_univ i))
    let d := energy univ (C i)
    let t := a/16/d
    have hd : 0 < d := h
    have small : 8*t^2*d ≤ |t| := by
      unfold t
      rw [abs_div,abs_div,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ)<16)]
      rw [div_div,div_div,div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : a^2 ≤ 2*|a| := by nlinarith [sq_abs a,abs_nonneg a]
      linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg d)]
    have b := tilt_bound (C i) univ small le_rfl t le_rfl (by simp [d])
    have e (r) : exp (f i r) = exp (-(a/16*(1+a))) * exp (t*dot univ (C i) r ^ 2) := by
      rw [← exp_add]
      unfold f t d
      congr 1
      ring
    simp_rw [e]
    rw [av_mul]
    refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    change exp (_ + (t+8*t^2*d)*d) = _
    congr 1
    unfold t
    field_simp
    ring
  have jensen (r) : exp (a/16*(sample C r / mass C - (1+a))) ≤ ∑ i, w i * exp (f i r) := by
    have e (i) : w i • f i r = (a/16/mass C)*(dot univ (C i) r ^ 2 -
        (1+a)*energy univ (C i)) := by
      rcases (energy_nn univ (C i)).eq_or_lt with hz | h
      · have h0 : ∀ j, C i j = 0 := by
          intro j
          have hh : C i j ^ 2 ≤ energy univ (C i) :=
            single_le_sum (f := fun k => C i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
          nlinarith
        simp [w,← hz,dot,h0]
      rw [smul_eq_mul]
      unfold w f
      field_simp
      ring
    have h := convexOn_exp.map_sum_le (p := fun i => f i r) hw ht (fun _ _ => Set.mem_univ _)
    simp_rw [e] at h
    rw [← mul_sum,sum_sub_distrib,← mul_sum] at h
    refine le_trans (le_of_eq ?_) h
    change exp (_ * (sample C r / mass C - _)) = exp (_ * (sample C r - _ * mass C))
    congr 1
    field_simp
    ring_nf; simp
  refine (av_mono jensen).trans ?_
  rw [av_sum univ (fun i r => w i * exp (f i r))]
  exact (sum_le_sum (fun i _ => row i)).trans_eq (by rw [← sum_mul,ht,one_mul])

end
end Papers.MatrixQueries.Sign
