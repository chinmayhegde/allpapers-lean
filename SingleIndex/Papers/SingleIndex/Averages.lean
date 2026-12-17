import Papers.SingleIndex.Embedding
open Real Finset
noncomputable section
namespace Papers.SingleIndex.Rows
open Sampling Symmetry Process
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Rows I E) {m : ℕ}

theorem mean_sum (m : ℕ) (F : I → ℝ) :
    (∑ s : Sample m I, mass X.p s * ∑ j, F (s j)) = m * ∑ i, X.p i * F i := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [marginal X.p F X.prob]
  simp [mul_sum]

theorem mean_sq (m : ℕ) (f : Sample m I → ℝ) :
    (∑ s, mass X.p s * f s)^2 ≤ ∑ s, mass X.p s * f s ^ 2 := by
  have h' := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le (p := fun s => |f s|)
    (fun s _ => X.mn s) (X.normed m) (fun s _ => show 0 ≤ |f s| from abs_nonneg _)
  simp only [smul_eq_mul,sq_abs] at h'
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans h'
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul,abs_of_nonneg (X.mn s)]

def small (r : ℝ) (s : Sample m I) := univ.filter (fun j => X.q (s j) * X.b < r)

def countCost (m : ℕ) (r : ℝ) := √((m:ℝ) * Fintype.card I * (r/X.b)^2)

/-- E√|S| for the sample positions whose original row norm is below r. -/
theorem small_average (m : ℕ) (r : ℝ) :
    (∑ s : Sample m I, mass X.p s * √((X.small r s).card:ℝ)) ≤ X.countCost m r := by
  let F (i : I) : ℝ := if X.q i * X.b < r then 1 else 0
  have h (i : I) : X.p i * F i ≤ (r/X.b)^2 := by
    unfold F
    split
    · next hi =>
        rw [mul_one,← sq_sqrt (X.pn i)]
        exact pow_le_pow_left₀ (sqrt_nonneg _) ((lt_div_iff₀ X.bp).mpr hi).le _
    rw [mul_zero]
    exact sq_nonneg _
  have he (s : Sample m I) : (√((X.small r s).card:ℝ))^2 = ∑ j, F (s j) := by
    rw [sq_sqrt (by positivity)]
    simp [small,F,← sum_filter]
  have ha := X.mean_sq m (fun s => √((X.small r s).card:ℝ))
  simp only [he,X.mean_sum] at ha
  have h' := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const,card_univ,nsmul_eq_mul] at h'
  refine (le_abs_self _).trans ?_
  rw [← sqrt_sq_eq_abs,countCost,mul_assoc]
  exact sqrt_le_sqrt (ha.trans (mul_le_mul_of_nonneg_left h' (by positivity)))

def envelope (r : ℝ) (s : Sample m I) := vec (fun j => X.b + r / X.q (s j))
def envelopeCost (m : ℕ) (r : ℝ) := √((m:ℝ) * (2*X.b^2 + 2*Fintype.card I*r^2))

theorem envelope_sq (m : ℕ) (r : ℝ) :
    (∑ s : Sample m I, mass X.p s * ‖X.envelope r s‖^2) ≤
      (m:ℝ) * (2*X.b^2 + 2*Fintype.card I*r^2) := by
  let F (i : I) := (X.b + r / X.q i)^2
  have h (i : I) : X.p i * F i ≤ X.p i * (2*X.b^2) + 2*r^2 := by
    have hp := X.pos i
    have he : X.p i * (r/X.q i)^2 = r^2 := by
      rw [div_pow,q,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
    unfold F
    linarith only [he,mul_nonneg hp.le (sq_nonneg (X.b-r/X.q i))]
  have he (s : Sample m I) : ‖X.envelope r s‖^2 = ∑ j, F (s j) := by
    rw [norm_formula,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  simp only [he,X.mean_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,X.prob,sum_const,card_univ,nsmul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

/-- Cauchy–Schwarz for the discretization expense in Lemma 24(iii).
The sampled operator and the envelope depend on the same row indices. -/
theorem envelope_average (m : ℕ) (r : ℝ) :
    ∑ s : Sample m I, mass X.p s * (‖X.envelope r s‖ * ‖X.matrix s‖) ≤
      X.envelopeCost m r * X.rms m := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun s : Sample m I => √(mass X.p s) * ‖X.envelope r s‖)
    (fun s => √(mass X.p s) * ‖X.matrix s‖)
  simp only [mul_pow,sq_sqrt (X.mn _)] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (X.envelope_sq m r)) (sqrt_nonneg _)))
  refine le_of_eq (sum_congr rfl fun s _ => ?_)
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (X.mn _)]

end Papers.SingleIndex.Rows
