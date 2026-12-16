import Papers.LowRank.Projections
import Papers.LowRank.Hessian

open Matrix MeasureTheory Real
open scoped Matrix.L2OpNorm InnerProductSpace ENNReal
namespace Papers.LowRank.Normal
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

theorem variable_moment {s t c : ℝ} (hs : 0 ≤ s) (small : s ≤ 1)
    (ht : t^2 = s^2/16) (e : t*c = t+6*s^2) :
    moment t c ≤ exp (-(5*s^2)) := by
  have l : -1/4 ≤ t := by nlinarith
  have u : t ≤ 1/4 := by nlinarith
  refine moment_le_rate (by linarith) (by nlinarith) ?_
  rw [e,show t+6*s^2-5*s^2 = t+s^2 by ring]
  nlinarith only [ht, sq_nonneg s, mul_nonneg (show 0 ≤ 1/2-t by linarith)
    (sq_nonneg (t+s^2)), mul_le_mul_of_nonneg_right u (sq_nonneg s)]

def sample (X : Matrix (Fin n) V ℝ) := (n:ℝ)⁻¹ • (Xᴴ * X)
def noise (r : Fin n → V → ℝ) := sample (Matrix.of r) - 1

omit [Fintype V] in
theorem noise_symm (r : Fin n → V → ℝ) : (noise r).IsHermitian := by
  simp [noise,sample,IsHermitian]

theorem noise_test (x : Vec V) (hx : ‖x‖ = 1) (r : Fin n → V → ℝ) :
    ⟪(noise r).toEuclideanLin x,x⟫_ℝ = (n:ℝ)⁻¹ * (∑ i, dot x (r i)^2) - 1 := by
  let R := Matrix.of r
  have m : (Rᴴ * R).toEuclideanLin x = Rᴴ.toEuclideanLin (R.toEuclideanLin x) := by
    ext i
    simp [toEuclideanLin_apply, mulVec_mulVec]
  have q : ‖R.toEuclideanLin x‖^2 = ∑ i, dot x (r i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [R,toEuclideanLin_apply,mulVec,dotProduct,dot,Real.norm_eq_abs,mul_comm]
  change ⟪toEuclideanLin ((n:ℝ)⁻¹ • (Rᴴ * R) - 1) x,x⟫_ℝ = _
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,m,
    toEuclideanLin_conjTranspose_eq_adjoint, inner_sub_left,real_inner_smul_left,
    LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,q]
  have e : toEuclideanLin (1 : Matrix V V ℝ) x = x := by ext; simp [toEuclideanLin_apply]
  rw [e,real_inner_self_eq_norm_sq,hx,one_pow]

theorem unit_tail (x : Vec V) (hx : ‖x‖ = 1) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1)
    (hn : 0 < n) :
    iid V n {r | ¬ |⟪(noise r).toEuclideanLin x,x⟫_ℝ| ≤ 24*s} ≤
      2 * ENNReal.ofReal (exp (n * (-(5*s^2)))) := by
  obtain ⟨m,law⟩ := projections (n := n) x hx
  let tail := fun (t c : ℝ) => {r : Fin n → V → ℝ | 1 ≤ test t c (fun i => dot x (r i))}
  have b (t c : ℝ) (ht : t^2 = s^2/16) (he : t*c = t+6*s^2) :
      iid V n (tail t c) ≤ ENNReal.ofReal (exp (n * (-(5*s^2)))) := by
    have z := chernoff_rate (n := n) (by nlinarith : t < 1/2) (variable_moment hs small ht he)
    have ms : Measurable (test (n := n) t c) := by unfold test; fun_prop
    rw [← law,Measure.map_apply m (measurableSet_le measurable_const ms)] at z
    exact z
  rw [two_mul]
  apply le_trans _ ((measure_union_le _ _).trans
    (add_le_add (b (s/4) (1+24*s) (by ring) (by ring))
      (b (-s/4) (1-24*s) (by ring) (by ring))))
  apply measure_mono
  intro r bad
  have pn : (0:ℝ) < n := by positivity
  simp only [Set.mem_setOf_eq,noise_test x hx,abs_le] at bad
  rcases not_and_or.mp bad with h|h
  · right
    change 1 ≤ test _ _ _
    rw [test,Real.one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (sub_nonpos.mpr ((inv_mul_le_iff₀ pn).mp (by linarith)))
  left
  change 1 ≤ test _ _ _
  rw [test,Real.one_le_exp_iff]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr ((le_inv_mul_iff₀ pn).mp (by linarith)))

end
end Papers.LowRank.Normal
