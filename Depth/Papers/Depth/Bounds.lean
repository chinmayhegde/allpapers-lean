import Papers.Depth.Scalar
import Papers.Depth.Convergence
namespace Papers.Depth
open Real Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def gram (X : J → I → ℝ) (n : ℝ) (i j : J) := (∑ k, X i k * X j k)/n

theorem gram_bounds (X : J → I → ℝ) {n μ : ℝ} (hn : 0 < n)
    (unit : ∀ i, ∑ k, X i k ^ 2 = n)
    (off : ∀ i j, i ≠ j → |gram X n i j| ≤ μ) (hm : 0 ≤ μ)
    (z : J → ℝ) (s : Finset J) {k : ℕ}
    (supp : ∀ i, i ∉ s → z i = 0) (size : s.card ≤ k) :
    (μ ≤ 1 → ‖fun i => ∑ j, gram X n i j*z j‖ ≤ Fintype.card J * ‖z‖) ∧
    ‖fun i => (∑ j, gram X n i j*z j) - z i‖ ≤ k*μ*‖z‖ := by
  have diag (i) : gram X n i i = 1 := by
    simp only [gram,← sq,unit,div_self hn.ne']
  have entry (hu : μ ≤ 1) (i j) : |gram X n i j| ≤ 1 := by
    by_cases h : i = j
    · simp [h,diag]
    exact (off i j h).trans hu
  have hz (j) : |z j| ≤ ‖z‖ := norm_le_pi_norm z j
  constructor
  · exact fun hu => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => lemma1 _ z (entry hu) hz i
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      coherence _ z s diag off hm (norm_nonneg _) hz supp size i

omit [DecidableEq J] in
theorem leak {N : ℕ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (e b p : ℕ → J → ℝ)
    (rec : ∀ t i, e (t+1) i = e t i*(1-c*(p t i+b t i)*|e t i|^r)^N) (t : ℕ) :
    let f := fun j => (1+c*(‖b j‖+‖p j‖)*‖e j‖^r)^N
    ‖e (t+1)‖ ≤ ‖e t‖ * f t ∧ ‖e t‖ ≤ ‖e 0‖ * ∏ j ∈ range t, f j := by
  let f := fun j => (1+c*(‖b j‖+‖p j‖)*‖e j‖^r)^N
  have step (j) : ‖e (j+1)‖ ≤ ‖e j‖ * f j := by
    unfold f
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he : |e j i| ≤ ‖e j‖ := norm_le_pi_norm (e j) i
    have hp : |p j i+b j i| ≤ ‖b j‖+‖p j‖ := by
      rw [add_comm (p j i)]
      exact (abs_add_le _ _).trans (add_le_add (norm_le_pi_norm (b j) i) (norm_le_pi_norm (p j) i))
    rw [Real.norm_eq_abs,rec,abs_mul,abs_pow]
    refine mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity) (by positivity)
    apply (abs_sub _ _).trans
    rw [abs_one,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hp hc)
      (rpow_le_rpow (abs_nonneg _) he hr) (by positivity) (by positivity))
  refine ⟨step t,?_⟩
  change ‖e t‖ ≤ ‖e 0‖ * ∏ j ∈ range t, f j
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ,← mul_assoc]
    exact (step t).trans (mul_le_mul_of_nonneg_right ih (by unfold f; positivity))

/-- On a single off-support coordinate of (15), take Gram = I, noise
correlation 1/8, N=3, α=1/4 and η=1/24. The first factor cannot be dropped. -/
theorem omitted_first :
    ∃ x : ℕ → ℝ, x 0 = (1/4)^3 ∧
      (∀ i, x (i+1) = update 3 (1/3) (1/4) (1/8) (x i)) ∧
      (∀ i, 0 < x i ∧ x i ≤ 1/8 ∧ |x i - 1/8| ≤ 1) ∧ x 0 < x 1 := by
  let x : ℕ → ℝ := Nat.rec ((1/4:ℝ)^3) (fun _ v => update 3 (1/3) (1/4) (1/8) v)
  have rec (i) : x (i+1) = update 3 (1/3) (1/4) (1/8) (x i) := rfl
  have eq : x 0 = (1/4)^3 := rfl
  have pos : 0 < x 0 := by rw [eq]; norm_num
  have le : x 0 < 1/8 := by rw [eq]; norm_num
  have b : rate 3 (1/3) (1/4) (1/8) ≤ 1 := by
    have h := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 1)
      (by norm_num : (0:ℝ) ≤ 1/3)
    norm_num [rate] at h ⊢
    linarith
  refine ⟨x,eq,rec,fun i => ?_,?_⟩
  · have s := lemma6_below (by norm_num) (by norm_num) pos le.le b rec i
    have l := pos.trans_le s.1
    have h := s.2.1.trans s.2.2
    exact ⟨l,h,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · have h := (up (by norm_num) (by norm_num) pos.le le.le b).2.2
    have p : 0 < rate 3 (1/3) (1/4) (x 0) := by unfold rate; positivity
    rw [show 1 = 0+1 from rfl,rec]
    linarith only [h,mul_pos p (sub_pos.mpr le)]

theorem growth {N k : ℕ} {r c B R : ℝ} (hr : 0 < r) (hk : (N:ℝ)*r = k)
    (hc : 0 ≤ c) (hb : 0 ≤ B) (hR : 0 < R) (small : c*B*R^r < 1)
    (x b : ℕ → ℝ) (h0 : 0 < x 0) (bound : ∀ i, |b i| ≤ B)
    (rec : ∀ i, x (i+1) = x i*(1+c*b i*(x i)^r)^N)
    (t : ℕ) (time : t*k*(c*B) ≤ 1/(x 0)^r - 1/R^r) :
    0 < x t ∧ x t ≤ R := by
  have aux (i : ℕ) (hi : i ≤ t) :
      0 < x i ∧ 1/(x 0)^r-i*k*(c*B) ≤ 1/(x i)^r ∧ x i ≤ R := by
    have finish (j : ℕ) (hj : j ≤ t) (hp : 0 < x j)
        (pot : 1/(x 0)^r-j*k*(c*B) ≤ 1/(x j)^r) : x j ≤ R := by
      apply le_of_not_gt
      intro gt
      have h := one_div_lt_one_div_of_lt (rpow_pos_of_pos hR r) (rpow_lt_rpow hR.le gt hr)
      have lt : (j:ℝ) ≤ t := by exact_mod_cast hj
      linarith only [pot,h,time,mul_le_mul_of_nonneg_right lt (show 0 ≤ (k:ℝ)*(c*B) by positivity)]
    induction i with
    | zero => exact ⟨h0,by simp,finish _ hi h0 (by simp)⟩
    | succ i ih =>
      obtain ⟨hp,prev,le⟩ := ih (by omega)
      let z := c*b i*(x i)^r
      have hz : |z| < 1 := by
        unfold z
        rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (rpow_nonneg hp.le _)]
        exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left (bound i) hc)
          (rpow_le_rpow hp.le le hr.le) (by positivity) (by positivity)) small
      have hf : 0 < 1+z := by linarith [(abs_lt.mp hz).1]
      have eq : x (i+1) = x i*(1+z)^N := rec i
      have pos : 0 < x (i+1) := by rw [eq]; positivity
      have pot : 1/(x 0)^r-↑(i+1)*k*(c*B) ≤ 1/(x (i+1))^r := by
        have dec : 1/(x i)^r - k*(c*b i) ≤ 1/(x (i+1))^r := by
          rw [eq,mul_rpow hp.le (by positivity),← rpow_natCast_mul hf.le,hk,rpow_natCast]
          apply (le_div_iff₀ (by positivity)).mpr
          rw [← mul_assoc,sub_mul,one_div,inv_mul_cancel₀ (rpow_pos_of_pos hp r).ne']
          have h := reverse_bernoulli hf.le k
          change (1-↑k*(c*b i)*(x i)^r)*(1+z)^k ≤ 1
          rw [mul_comm]
          simpa [z,mul_assoc] using h
        push_cast
        linarith only [prev,dec,mul_le_mul_of_nonneg_left (abs_le.mp (bound i)).2
          (show 0 ≤ (k:ℝ)*c by positivity)]
      exact ⟨pos,pot,finish _ hi pos pot⟩
  exact ⟨(aux t le_rfl).1,(aux t le_rfl).2.2⟩

/-- Paper constants with denominators cleared, r = (N-2)/N. -/
theorem lemma5 {N : ℕ} (hn : 3 ≤ N) {r η B : ℝ}
    (ratio : (N:ℝ)*r = (N:ℝ)-2) (he : 0 < η) (hb : 0 < B)
    (x b : ℕ → ℝ) (h0 : 0 < x 0) (bound : ∀ i, |b i| ≤ B)
    (rec : ∀ i, x (i+1) = x i*(1+2*N*η*b i*(x i)^r)^N)
    (step : 4*N*(N-1:ℝ)*B*(x 0)^(r/2)*η ≤ 1)
    (t : ℕ) (time : t*(8*N*(N-1:ℝ)*η*B) < 1/(x 0)^r-1/(x 0)^(r/2)) :
    x t ≤ √(x 0) := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hr : 0 < r := pos_of_mul_pos_right (by linarith : 0 < (N:ℝ)*r) (by positivity)
  have hk : (N:ℝ)*r = ↑(N-2 : ℕ) := by rw [Nat.cast_sub (by omega)]; simpa
  have eq : (√(x 0))^r = (x 0)^(r/2) := by
    rw [sqrt_eq_rpow,← rpow_mul h0.le]; congr 1; ring
  refine (growth hr hk (by positivity : 0 ≤ 2*(N:ℝ)*η) hb.le (sqrt_pos.mpr h0)
    ?_ x b h0 bound rec t ?_).2
  · rw [eq]
    linarith only [step,mul_le_mul_of_nonneg_right h
      (show 0 ≤ (N:ℝ)*B*(x 0)^(r/2)*η by positivity),
      show 0 ≤ (N:ℝ)*B*(x 0)^(r/2)*η by positivity]
  · rw [eq,Nat.cast_sub (by omega)]
    push_cast
    linarith only [time,mul_le_mul_of_nonneg_right h
      (show 0 ≤ (t:ℝ)*N*η*B by positivity),show 0 ≤ (t:ℝ)*N*η*B by positivity]
end
end Papers.Depth
