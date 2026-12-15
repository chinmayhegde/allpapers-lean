import Papers.Noise
import Papers.Core

open scoped InnerProductSpace
namespace Papers.Depth
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rowwise form of Appendix A.3, Lemma 2, with a support of size at most k. -/
theorem coherence (G : ι → ι → ℝ) (z : ι → ℝ) (s : Finset ι) {k : ℕ} {μ R : ℝ}
    (diag : ∀ i, G i i = 1) (off : ∀ i j, i ≠ j → |G i j| ≤ μ)
    (hm : 0 ≤ μ) (hr : 0 ≤ R) (hz : ∀ i, |z i| ≤ R)
    (supp : ∀ i, i ∉ s → z i = 0) (size : s.card ≤ k) (i : ι) :
    |(∑ j, G i j * z j) - z i| ≤ k*μ*R := by
  let f := fun j => G i j*z j - (if i = j then z j else 0)
  have eq : (∑ j, G i j*z j) - z i = ∑ j ∈ s, f j := by
    rw [sum_subset (subset_univ s) (f := f) (by
      intro j _ hj
      simp [f,supp j hj])]
    simp [f,sum_sub_distrib]
  rw [eq]
  calc
    _ ≤ ∑ j ∈ s, |f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, μ*R := by
      apply sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simpa [f,diag] using mul_nonneg hm hr
      · simpa [f,hij,abs_mul] using mul_le_mul (off i j hij) (hz j) (abs_nonneg _) hm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, mul_assoc (k:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

/-- The growth estimate behind Lemma 5 in latent coordinates, k = N-2.
The potential decreases at most linearly, even with time-dependent perturbations. -/
theorem potential {u v B : ℝ} (k : ℕ) (hu : 0 < u) (hv : 0 < v)
    (step : v ≤ u*(1+B*u^k)) :
    1/u^k-k*B ≤ 1/v^k := by
  have h1 : 1-B*u^k ≤ u/v := by
    rw [le_div_iff₀ hv]
    by_cases h : 0 ≤ 1-B*u^k
    · linarith only [mul_le_mul_of_nonneg_left step h,mul_nonneg hu.le (sq_nonneg (B*u^k))]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hv.le).trans hu.le
  by_cases hs : B*u^k ≤ 1
  · have h := (one_add_mul_le_pow (a := -(B*u^k)) (by linarith) k).trans
      (pow_le_pow_left₀ (by linarith) (by simpa [sub_eq_add_neg] using h1 : 1+ -(B*u^k) ≤ u/v) k)
    rw [div_pow] at h
    apply le_of_mul_le_mul_right _ (pow_pos hu k)
    rw [sub_mul,one_div,inv_mul_cancel₀ (pow_pos hu k).ne',one_div,inv_mul_eq_div]
    linarith
  · cases k with
    | zero => simp
    | succ n =>
      have hx : 1/u^(n+1) ≤ B := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hB := (show 0 < 1/u^(n+1) by positivity).le.trans hx
      rw [Nat.cast_succ]
      linarith only [hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hB,
        show 0 ≤ 1/v^(n+1) by positivity]

theorem early_stop (u : ℕ → ℝ) (k : ℕ) {B R : ℝ} (hr : 0 < R)
    (pos : ∀ i, 0 < u i) (step : ∀ i, u (i+1) ≤ u i*(1+B*(u i)^k))
    (n : ℕ) (window : n*k*B ≤ 1/(u 0)^k-1/R^k) :
    (u n)^k ≤ R^k := by
  have aux (i : ℕ) : 1/(u 0)^k-i*k*B ≤ 1/(u i)^k := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih,potential k (pos i) (pos (i+1)) (step i)]
  apply (one_div_le_one_div (pow_pos hr k) (pow_pos (pos n) k)).mp
  linarith only [window,aux n]

theorem off_support (G : ι → ι → ℝ) (z : ι → ℝ) (s : Finset ι)
    {k : ℕ} {μ R noise : ℝ} (diag : ∀ i, G i i = 1)
    (off : ∀ i j, i ≠ j → |G i j| ≤ μ) (hm : 0 ≤ μ) (hr : 0 ≤ R)
    (hz : ∀ i, |z i| ≤ R) (supp : ∀ i, i ∉ s → z i = 0)
    (size : s.card ≤ k) {i : ι} (hi : i ∉ s)
    (b : ι → ℝ) (hb : |b i| ≤ noise) :
    |(∑ j, G i j*z j) - b i| ≤ k*μ*R + noise := by
  have h := coherence G z s diag off hm hr hz supp size i
  rw [supp i hi,sub_zero] at h
  exact (abs_sub _ _).trans (add_le_add h hb)

theorem noisy_window (G : ι → ι → ℝ) (s : Finset ι) (z : ℕ → ι → ℝ)
    (u : ℕ → ℝ) (b : ι → ℝ) {k N : ℕ} {μ R η noise T : ℝ}
    (diag : ∀ i, G i i = 1) (off : ∀ i j, i ≠ j → |G i j| ≤ μ)
    (hm : 0 ≤ μ) (hr : 0 ≤ R) (he : 0 ≤ η) (ht : 0 < T)
    (hz : ∀ t i, |z t i| ≤ R) (supp : ∀ t i, i ∉ s → z t i = 0)
    (size : s.card ≤ k) {i : ι} (hi : i ∉ s) (hb : |b i| ≤ noise)
    (pos : ∀ j, 0 < u j)
    (update : ∀ j, u (j+1) = u j*(1-η*((∑ l, G i l*z j l)-b i)*u j^N))
    (n : ℕ) (budget : n*N*(η*(k*μ*R+noise)) ≤ 1/(u 0)^N-1/T^N) :
    (u n)^N ≤ T^N := by
  apply early_stop u N ht pos _ n budget
  intro j
  have a := (abs_le.mp (off_support G (z j) s diag off hm hr (hz j) (supp j) size hi b hb)).1
  rw [update]
  apply mul_le_mul_of_nonneg_left _ (pos j).le
  linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg he (pow_nonneg (pos j).le N))]
end Papers.Depth

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace Papers.Depth
theorem lemma1 {I : Type} [Fintype I] (G : I → I → ℝ) (z : I → ℝ) {R : ℝ}
    (h : ∀ i j, |G i j| ≤ 1) (hz : ∀ i, |z i| ≤ R) (i : I) :
    |∑ j, G i j*z j| ≤ Fintype.card I * R := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : I, R)
  · apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h i j)).trans (hz j)
  simp

/-- Column norms are √n. The threshold t is on the averaged correlation. -/
theorem lemma3 {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] [Fintype J] {ξ : I → Ω → ℝ} {σ : ℝ≥0} (ind : iIndepFun ξ μ)
    (sub : ∀ i, HasSubgaussianMGF (ξ i) σ μ)
    (X : J → I → ℝ) {n : ℝ} (hn : 0 < n) (unit : ∀ j, ∑ i, X j i ^ 2 = n)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j, t ≤ |(∑ i, X j i * ξ i ω)/n|} ≤
      Fintype.card J * (2*ENNReal.ofReal (exp (-(n*t)^2/(2*(n*σ))))) := by
  have h := Noise.simultaneous ind sub Finset.univ X (fun j _ => unit j) (mul_nonneg hn.le ht)
  rw [Finset.card_univ] at h
  apply le_trans _ h
  apply measure_mono
  rintro ω ⟨j,a⟩
  rw [abs_div,abs_of_pos hn,le_div_iff₀ hn,mul_comm] at a
  exact ⟨j,Finset.mem_univ _,a⟩
end Papers.Depth
