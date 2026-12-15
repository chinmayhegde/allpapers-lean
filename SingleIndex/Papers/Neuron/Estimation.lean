import Papers.Leverage
import Papers.Learner
import Papers.Ball
import Papers.Core

open scoped InnerProductSpace
namespace Papers.Neuron
open Finset
variable {ι : Type*} [Fintype ι]

/-- A single leverage draw, including rows of leverage zero.
u is the nonlinear response difference, v is the linear difference. -/
theorem moments (p u v : ι → ℝ) {L d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (lip : ∀ i, u i ^ 2 ≤ L^2 * v i ^ 2)
    (lev : ∀ i, v i ^ 2 ≤ p i * d * ∑ j, v j ^ 2) :
    let Y := fun i => u i ^ 2 / p i
    let μ := ∑ i, u i ^ 2
    (∑ i, p i * Y i) = μ ∧
      (∑ i, p i * (Y i-μ)^2) ≤ d*L^4*(∑ i, v i ^ 2)^2 := by
  let Y := fun i => u i ^ 2 / p i
  let μ := ∑ i, u i ^ 2
  let R := ∑ i, v i ^ 2
  have bound (i : ι) : u i ^ 2 ≤ L^2*(p i*d*R) :=
    (lip i).trans (mul_le_mul_of_nonneg_left (lev i) (sq_nonneg _))
  have exactRow (i : ι) : p i * Y i = u i ^ 2 := by
    by_cases h : p i = 0
    · have b := bound i
      rw [h] at b ⊢
      nlinarith [sq_nonneg (u i)]
    · exact mul_div_cancel₀ _ h
  have unbiased : ∑ i, p i*Y i = μ := sum_congr rfl (fun i _ => exactRow i)
  refine ⟨unbiased,?_⟩
  have second : ∑ i, p i * Y i ^ 2 ≤ d*L^4*R^2 := by
    calc
      _ ≤ ∑ i, d*L^4*R*v i^2 := by
        apply sum_le_sum
        intro i _
        have cap : Y i ≤ L^2*d*R := by
          rcases (hp i).eq_or_lt with h|h
          · have hr : 0 ≤ R := sum_nonneg (fun j _ => sq_nonneg _)
            simp only [Y,← h,div_zero]
            positivity
          · apply (div_le_iff₀ h).mpr
            linarith only [bound i]
        have yn : 0 ≤ Y i := div_nonneg (sq_nonneg _) (hp i)
        rw [sq (Y i),← mul_assoc,exactRow]
        linarith only [mul_le_mul (lip i) cap yn (by positivity)]
      _ = _ := by rw [← mul_sum]; unfold R; ring
  have identity : ∑ i, p i * (Y i-μ)^2 =
      (∑ i, p i * Y i ^ 2) - (∑ i, p i * Y i)*(2*μ) + (∑ i, p i)*μ^2 := by
    rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  change ∑ i, p i * (Y i-μ)^2 ≤ d*L^4*R^2
  rw [identity,unbiased,total]
  nlinarith [sq_nonneg μ]

/- Finite-product second moment. Each centered row statistic has mean
zero. The product laws in the two assumptions can be checked pairwise. -/
omit [Fintype ι] in
theorem batch {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    {m : ℕ} (X : Fin m → Ω → ℝ) {V t : ℝ} (ht : 0 < t)
    (cross : ∀ i j, i ≠ j → ∑ o, w o * (X i o * X j o) = 0)
    (var : ∀ i, ∑ o, w o * X i o ^ 2 ≤ V) :
    (∑ o ∈ univ.filter (fun o => t ≤ |∑ i, X i o|), w o)*t^2 ≤ m*V := by
  let S := fun o => ∑ i, X i o
  have second : (∑ o, w o*(S o)^2) ≤ m*V := by
    have eq : (∑ o, w o*(S o)^2) =
        ∑ i, ∑ j, ∑ o, w o * (X i o*X j o) := by
      simp only [S,sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp [mul_comm]
    rw [eq]
    calc
      _ ≤ ∑ _ : Fin m, V := by
        apply sum_le_sum; intro i _
        rw [sum_eq_single i]
        · simpa [sq] using var i
        · intro j _ h; exact cross i j h.symm
        simp
      _ = _ := by simp
  rw [Finset.sum_mul]
  apply le_trans _ second
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (univ.filter (fun o => t ≤ |∑ i, X i o|)))
    (fun o _ _ => mul_nonneg (hw o) (sq_nonneg _)))
  apply Finset.sum_le_sum
  intro o ho
  have h := (Finset.mem_filter.mp ho).2
  have q := pow_le_pow_left₀ ht.le h 2
  rw [sq_abs] at q
  exact mul_le_mul_of_nonneg_left q (hw o)
end Papers.Neuron

namespace Papers.Neuron
open Sampling Learner Finset Real Module
variable {I : Type} [Fintype I] {m : ℕ}

/-- Lemma 2 with the paper's constant, for independent draws with replacement.
The zero response and zero probability cases are included. -/
theorem lemma2 (p u v : I → ℝ) {d L ε δ : ℝ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (hd : 0 < d)
    (lip : ∀ i, u i ^ 2 ≤ L^2 * v i ^ 2)
    (lev : ∀ i, v i ^ 2 ≤ p i * d * ∑ j, v j ^ 2)
    (he : 0 < ε) (he' : ε ≤ 1) (hd' : 0 < δ)
    (budget : 3*d*log (2/δ) / ε^2 ≤ m) :
    (∑ s : Fin m → I, if ε*(L^2 * ∑ j, v j^2) <
      |estimate p (fun i => u i^2) s - ∑ i, u i^2| then mass p s else 0) ≤ δ := by
  apply le_trans (deviation p (fun i => u i^2) hm hp total hd (fun _ => sq_nonneg _)
    (fun i => (lip i).trans (by linarith only [mul_le_mul_of_nonneg_left (lev i) (sq_nonneg L)]))
    (by rw [mul_sum]; exact sum_le_sum fun i _ => lip i) he he')
  rw [neg_mul,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← div_le_iff₀' hd',← log_le_iff_le_exp (by positivity),le_div_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ (by positivity)).mp budget]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A regularized version of the single neuron learner. Coordinates are
orthonormalized and the link Lipschitz scale is absorbed in the parameter.
Uniform control of the sampled linear map removes the dimension
dependence from the covering radius. -/
theorem learner (p : I → ℝ) (f : E → I → ℝ) (y : I → ℝ) (u : E)
    (v : (Fin m → I) → E) {d ε : ℝ} {N : ℕ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < N) (mesh : 2 ≤ ε*N^2)
    (X : E →ₗ[ℝ] (I → ℝ)) (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2)
    (opt : ∀ s, sketch p s (f (v s)) y + ε*‖v s‖^2 ≤ sketch p s (f u) y + ε*‖u‖^2) :
    (∑ s : Fin m → I, if 46004*cost (f u) y + 46*ε*‖u‖^2 < cost (f (v s)) y
      then mass p s else 0) ≤ 1/1000 +
      ((4*N)^finrank ℝ E : ℕ) * (2*exp (-(m:ℝ)*(ε/4)^2/(3*d))) +
      Leverage.risk m (finrank ℝ E) 1 d := by
  classical
  let R := 1000*cost (f u) y + ε*‖u‖^2
  have nonneg : 0 ≤ cost (f u) y := sum_nonneg fun i _ => sq_nonneg _
  have hr : 0 ≤ R := by unfold R; positivity
  let b := √(R/ε)
  have eq : b^2 = R/ε := Real.sq_sqrt (by positivity)
  obtain ⟨T,card,small,near⟩ := Ball.net E (show 0 ≤ b from sqrt_nonneg _) hn
  have bd (w z : E) : ‖w-z‖^2 ≤ 2*‖w‖^2+2*‖z‖^2 := by
    simpa using sq_triangle w (0:E) z
  have hdp : 0 < d := by linarith
  have lip (w z) : cost (f w) (f z) ≤ ‖w-z‖^2 :=
    (sum_le_sum (s := univ) fun i _ => link w z i).trans (iso _).le
  apply le_trans _ (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (show (Fintype.card T:ℝ) ≤ (((4*N)^finrank ℝ E : ℕ):ℝ) by
      exact_mod_cast (Fintype.card_coe T).le.trans card) (by positivity)))
    (Leverage.uniform p X hm hp total hdp (by norm_num) (by norm_num) iso lev))
  refine erm_on p f y (fun w => ‖w‖^2) u v (fun j : T => j.val) hm hp total hdp he he'
    (fun _ => sq_nonneg _) (fun j i => ((link j.val u i).trans (lev _ i)).trans
      (mul_le_mul_of_nonneg_left (bd _ _) (mul_nonneg (hp i) hdp.le)))
    (fun j => (lip j.val u).trans (bd _ _)) opt (Leverage.good p X 1) ?_
  intro s good w loc
  have hw : ‖w‖ ≤ b := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [eq,le_div_iff₀ he]
    exact (mul_comm _ _).le.trans loc
  obtain ⟨z,hz,gap⟩ := near w hw
  have close : 2 * ‖w-z‖^2 ≤ R := by
    rw [dist_eq_norm] at gap
    apply (mul_le_mul mesh (pow_le_pow_left₀ (norm_nonneg _) gap 2) (sq_nonneg _) (by positivity)).trans
    rw [div_pow,eq]
    exact le_of_eq (by field_simp)
  refine ⟨⟨z,hz⟩,?_,?_,?_⟩
  · change ε*‖z‖^2 ≤ R
    rw [← le_div_iff₀' he,← eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (small z hz) _
  · exact (lip w z).trans ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num)).trans close)
  have upper := (good (z-w)).2
  rw [Leverage.energy _ _ _ hp,norm_sub_rev z w,show (1:ℝ)+1 = 2 by norm_num] at upper
  apply le_trans _ (upper.trans close)
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
    div_le_div_of_nonneg_right (link z w _) (hp _)) (by positivity)

noncomputable section
def objective (p : I → ℝ) (f : E → I → ℝ) (ε : ℝ)
    (s : Fin m → I) (labels : Fin m → ℝ) (x : E) :=
  (∑ j, (f x (s j) - labels j)^2 / p (s j))/m + ε*‖x‖^2

omit [Fintype I] in
theorem minimizer (p : I → ℝ) (f : E → I → ℝ) {ε : ℝ} (hp : ∀ i, 0 ≤ p i)
    (he : 0 < ε) (hc : ∀ i, Continuous fun x => f x i)
    (s : Fin m → I) (labels : Fin m → ℝ) :
    ∃ z, ∀ x, objective p f ε s labels z ≤ objective p f ε s labels x := by
  let F := objective p f ε s labels
  have cont : Continuous F := by
    apply Continuous.add
    · apply Continuous.div_const
      apply continuous_finset_sum
      intro j _
      exact (((hc _).sub continuous_const).pow _).div_const _
    exact continuous_const.mul (continuous_norm.pow 2)
  have low (x : E) : ε*‖x‖^2 ≤ F x :=
    le_add_of_nonneg_left (div_nonneg
      (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hp _)) (by positivity))
  let b := √(F 0/ε)
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have zero : (0:E) ∈ Metric.closedBall (0:E) b :=
    Metric.mem_closedBall_self (sqrt_nonneg _)
  obtain ⟨z,_,best⟩ := (isCompact_closedBall (0:E) b).exists_isMinOn ⟨0,zero⟩ cont.continuousOn
  refine ⟨z,fun x => ?_⟩
  rcases le_total (F 0) (F x) with h|h
  · exact (best zero).trans h
  apply best
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' he).mpr ((low x).trans h))

omit [Fintype I] [FiniteDimensional ℝ E] in
theorem regular (f : E → I → ℝ) (X : E →ₗ[ℝ] (I → ℝ))
    (bound : ∀ x i, X x i ^ 2 ≤ ‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2) (i : I) :
    Continuous fun x => f x i := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro w z
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Real.norm_eq_abs,sq_abs]
  exact (link _ _ _).trans (bound _ _)

/-- The estimator is chosen before the response vector or comparator.
At application time its only label input is a vector of length m. -/
theorem theorem1 (p : I → ℝ) (f : E → I → ℝ) {d ε : ℝ} {N : ℕ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < N) (mesh : 2 ≤ ε*N^2)
    (X : E →ₗ[ℝ] (I → ℝ)) (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2) :
    ∃ fit : (Fin m → I) → (Fin m → ℝ) → E, ∀ (y : I → ℝ) (u : E),
    (∑ s : Fin m → I, if 46004*cost (f u) y + 46*ε*‖u‖^2 < cost (f (fit s (y ∘ s))) y
      then mass p s else 0) ≤ 1/1000 +
      ((4*N)^finrank ℝ E : ℕ) * (2*exp (-(m:ℝ)*(ε/4)^2/(3*d))) +
      Leverage.risk m (finrank ℝ E) 1 d := by
  have bound (x : E) (i : I) : X x i ^ 2 ≤ ‖x‖^2 :=
    (single_le_sum (s := univ) (f := fun j => X x j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans (iso x).le
  choose fit best using minimizer (m := m) p f hp he (regular f X bound link)
  exact ⟨fit,fun y u => learner p f y u (fun s => fit s (y ∘ s)) hm hp total hd he he' hn
    mesh X iso lev link (fun s => best s (y ∘ s) u)⟩
end

theorem confidence {d a : ℝ} {K : ℕ} (hd : 0 < d) (ha : 0 < a) (hk : 0 < K)
    (size : 3*d*log (50*K) / a^2 ≤ m) :
    (K:ℝ)*(2*exp (-(m:ℝ)*a^2/(3*d))) ≤ 1/25 := by
  have h : 50*(K:ℝ) ≤ exp ((m:ℝ)*a^2/(3*d)) := by
    rw [← log_le_iff_le_exp (by positivity),le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity)).mp size]
  rw [neg_mul,neg_div,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [h]

/-- A concrete probability statement. Choose the least integer N with
N² ≥ 92/ε. With d equal to the dimension, the budget is of order
d² log(2/ε) / ε². -/
theorem guarantee (p : I → ℝ) (f : E → I → ℝ) {d ε : ℝ} {N : ℕ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < N) (mesh : 92 ≤ ε*N^2)
    (X : E →ₗ[ℝ] (I → ℝ)) (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2)
    (b : 3*d*log (50*(((4*N)^finrank ℝ E : ℕ):ℝ)) / ((ε/46)/4)^2 ≤ m)
    (b' : 3*d*log (50*((40000^finrank ℝ E : ℕ):ℝ)) / (1/2)^2 ≤ m) :
    ∃ fit : (Fin m → I) → (Fin m → ℝ) → E, ∀ (y : I → ℝ) (u : E),
    (∑ s : Fin m → I, if 46004*cost (f u) y + ε*‖u‖^2 < cost (f (fit s (y ∘ s))) y
      then mass p s else 0) < 1/10 := by
  obtain ⟨fit,h⟩ := theorem1 p f hm hp total hd (show 0 < ε/46 by positivity)
    (by linarith) hn (by linarith) X iso lev link
  refine ⟨fit,fun y u => ?_⟩
  specialize h y u
  rw [show 46*(ε/46) = ε by ring] at h
  apply lt_of_le_of_lt h
  have hd' : 0 < d := by linarith
  unfold Leverage.risk
  linarith only [confidence hd' (by positivity) (by positivity) b,
    confidence hd' (by positivity) (by positivity) b']
end Papers.Neuron
