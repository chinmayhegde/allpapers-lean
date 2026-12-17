import Papers.LowRank.Whitened
import Papers.LowRank.Net
import Mathlib.Data.Complex.ExponentialBounds

open Matrix MeasureTheory Real
open scoped Matrix.L2OpNorm InnerProductSpace ENNReal
namespace Papers.LowRank.Normal
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

theorem ball_tail (x : Vec V) (hx : ‖x‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1)
    (hn : 0 < n) :
    iid V n {r | ¬ |⟪(noise r).toEuclideanLin x,x⟫_ℝ| ≤ 24*s} ≤
      2 * ENNReal.ofReal (exp (n * (-(5*s^2)))) := by
  by_cases eq : x = 0
  · simp [eq,hs]
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y,norm_smul,eq]
  refine le_trans (measure_mono ?_) (unit_tail y hy hs small hn)
  intro r bad good
  apply bad
  change |⟪(noise r).toEuclideanLin y,y⟫_ℝ| ≤ 24*s at good
  have e : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr eq) x
  calc
    _ = |⟪(noise r).toEuclideanLin (‖x‖ • y),‖x‖ • y⟫_ℝ| := by rw [e]
    _ ≤ 1*(1*(24*s)) := by
      rw [map_smul,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,abs_norm]
      gcongr
    _ = _ := by ring

theorem union_cost {k p n : ℕ} {s : ℝ} (hk : k ≤ 32^p) (he : n*s^2 = p) :
    (k:ℝ≥0∞) * (2 * ENNReal.ofReal (exp (n * (-(5*s^2))))) ≤
    2 * ENNReal.ofReal (exp (-(p:ℝ))) := by
  have q : (32:ℝ) ≤ exp 4 := by
    rw [show (4:ℝ) = (4:ℕ)* (1:ℝ) by norm_num, exp_nat_mul]
    exact (show (32:ℝ) ≤ 2.7^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) 4)
  have a : (k:ℝ) ≤ exp (p*(4:ℝ)) := by
    rw [exp_nat_mul]
    exact (show (k:ℝ) ≤ 32^p by exact_mod_cast hk).trans (pow_le_pow_left₀ (by norm_num) q _)
  rw [mul_left_comm]
  apply mul_le_mul_left'
  have b := mul_le_mul_of_nonneg_right a (exp_pos (n * (-(5*s^2)))).le
  rw [← exp_add,show p*(4:ℝ) + n * (-(5*s^2)) = -(p:ℝ) by linarith] at b
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal b

set_option maxHeartbeats 600000 in
theorem white_covariance (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < n)
    (size : Fintype.card V ≤ n) :
    iid V n {r | ¬ ‖noise r‖ ≤ 96*√(Fintype.card V/(n:ℝ))} ≤
    2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ))) := by
  let s := √(Fintype.card V/(n:ℝ))
  have pn : 0 < (n:ℝ) := by positivity
  have e : n*s^2 = (Fintype.card V:ℝ) := by
    unfold s
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ pn.ne']
  have small : s ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    rw [one_pow,div_le_iff₀ pn,one_mul]
    exact ⟨zero_le_one,by exact_mod_cast size⟩
  obtain ⟨T,num,inside,cover⟩ := Ball.net (Vec V) (N := 8) zero_le_one (by decide)
  have num' : T.card ≤ 32 ^ Fintype.card V := by simpa [Vec] using num
  let fail := fun x : Vec V => {r : Fin n → V → ℝ | ¬ |⟪(noise r).toEuclideanLin x,x⟫_ℝ| ≤ 24*s}
  refine le_trans (b := iid V n (⋃ x ∈ T, fail x)) ?_ ?_
  · apply measure_mono
    intro r bad
    by_contra no
    apply bad
    rw [l2_opNorm_def]
    have q := quadratic_net (noise r).toEuclideanLin.toContinuousLinearMap
      (isHermitian_iff_isSymmetric.mp (noise_symm r)) inside
      (by simpa using cover) (show 0 ≤ 24*s by unfold s; positivity)
      (fun x hx => by
        by_contra h
        exact no (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,h⟩⟩))
    exact q.trans_eq (by unfold s; ring)
  apply (measure_biUnion_finset_le (μ := iid V n) T fail).trans
  refine (Finset.sum_le_sum (fun x hx => ball_tail x (inside x hx) (sqrt_nonneg _) small hn)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact union_cost num' e

/-- Rows of R B are independent centered Gaussian samples with covariance Bᵀ B.
The operator bound retains this scale. -/
theorem covariance_tail (B : Matrix V V ℝ) (hn : 0 < n) (size : Fintype.card V ≤ n) :
    iid V n {r | ¬ ‖sample (Matrix.of r * B) - Bᴴ * B‖ ≤
      96*‖Bᴴ * B‖*√(Fintype.card V/(n:ℝ))} ≤
    2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ))) := by
  refine le_trans (measure_mono ?_) (white_covariance V hn size)
  intro r bad h
  apply bad
  have eq : sample (Matrix.of r * B) - Bᴴ * B = Bᴴ * noise r * B := by
    simp only [noise,sample,conjTranspose_mul,mul_sub,sub_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_assoc,mul_one]
  rw [eq,l2_opNorm_conjTranspose_mul_self]
  calc
    _ ≤ ‖Bᴴ‖ * ‖noise r‖ * ‖B‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖B‖ * (96*√(Fintype.card V/(n:ℝ))) * ‖B‖ := by
      rw [l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by ring

end
end Papers.LowRank.Normal
