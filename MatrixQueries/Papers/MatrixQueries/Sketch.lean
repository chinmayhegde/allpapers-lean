import Papers.Embedding
import Mathlib.Analysis.Convex.Jensen
open MeasureTheory Real Finset Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.MatrixQueries
noncomputable section
variable {V I J : Type} [Fintype V] [Fintype I] {n : ℕ} {a : ℝ}

def frob {W : Type} [Fintype W] (C : I → Vec W) := ∑ i, ‖C i‖^2

def score (r : Fin n → V → ℝ) (C : I → Vec V) := frob (fun i => matrix r (C i))

def exponent (a : ℝ) (x : Vec V) (r : Fin n → V → ℝ) :=
  a/16*(n*(‖matrix r (‖x‖⁻¹ • x)‖^2-(1+a)))

theorem mgf_row (hn : 0 < n) (x : Vec V) (hx : x ≠ 0) (a : ℝ) :
    (∫ r, exp (exponent a x r) ∂iid V n) = moment (a/16) (1+a)^n := by
  have h : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul,Real.norm_eq_abs,(norm_pos_iff.mpr hx).ne']
  obtain ⟨m,l⟩ := iid_law V hn _ h
  rw [← product,← l,integral_map m.aemeasurable
    (show Measurable (test (n := n) (a/16) (1+a)) by unfold test; fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with r
  change exp (exponent a x r) = test _ _ (whiten (matrix r (‖x‖⁻¹ • x)))
  rw [test,scaled,← mul_sub]; rfl

/-- Jensen across rows of C, using their energy fractions. This avoids
a union bound over rows, which would add a logarithmic factor. -/
theorem one_tail (hn : 0 < n) (C : I → Vec V) (lo : -1 ≤ a) (hi : a ≤ 1) :
    iid V n {r | 0 < a*(score r C-(1+a)*frob C)} ≤ rate n a := by
  classical
  by_cases all : ∀ i, C i = 0
  · simp [score,frob,all]
  push_neg at all
  obtain ⟨j,hj⟩ := all
  have pos : 0 < frob C := sum_pos' (fun i _ => sq_nonneg _)
    ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) 2⟩
  let w := fun i => ‖C i‖^2/frob C
  have wp (i : I) (_ : i ∈ univ) : 0 ≤ w i := by unfold w; positivity
  have total : ∑ i, w i = 1 := by unfold w; rw [← sum_div]; exact div_self pos.ne'
  let t := a/16
  have p : 0 < moment t (1+a) := by
    have : 0 < 1/2-t := by unfold t; linarith
    unfold moment; positivity
  let f := fun i (r : Fin n → V → ℝ) => w i * exp (exponent a (C i) r)
  have integral (i : I) : (∫ r, f i r ∂iid V n) = w i * moment t (1+a)^n := by
    unfold f
    rw [integral_const_mul]
    by_cases h : C i = 0
    · simp [w,h]
    rw [mgf_row hn _ h]
  have int (i : I) (_ : i ∈ univ) : Integrable (f i) (iid V n) := by
    by_cases h : C i = 0
    · simp [f,w,h]
    by_contra no
    have hw : 0 < w i := div_pos (pow_pos (norm_pos_iff.mpr h) _) pos
    exact (mul_pos hw (pow_pos p n)).ne' ((integral i).symm.trans (integral_undef no))
  let F := fun r => ∑ i, f i r
  have good : Integrable F (iid V n) := integrable_finset_sum _ int
  have nn : ∀ r, 0 ≤ F r := fun r => sum_nonneg (fun i hi => mul_nonneg (wp i hi) (exp_pos _).le)
  have b := meas_ge_le_lintegral_div (μ := iid V n) (good.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (ε := 1) one_ne_zero ENNReal.one_ne_top
  rw [div_one,← ofReal_integral_eq_lintegral_ofReal good (Filter.Eventually.of_forall nn)] at b
  apply le_trans _ (b.trans ?_)
  · apply measure_mono
    intro r bad
    suffices 1 ≤ F r by simpa using ENNReal.ofReal_le_ofReal this
    apply le_trans _ (convexOn_exp.map_sum_le (p := fun i => exponent a (C i) r)
      wp total (fun _ _ => Set.mem_univ _))
    rw [Real.one_le_exp_iff]
    have e (i : I) : w i • exponent a (C i) r =
        (a/16*n/frob C)*(‖matrix r (C i)‖^2-(1+a)*‖C i‖^2) := by
      by_cases h : C i = 0
      · simp [h,w]
      have hp := norm_pos_iff.mpr h
      unfold exponent w
      rw [smul_eq_mul,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
      field_simp
      ring
    simp_rw [e]
    rw [← mul_sum,sum_sub_distrib,← mul_sum]
    change 0 ≤ a/16*n/frob C*(score r C-(1+a)*frob C)
    change 0 < a*(score r C-(1+a)*frob C) at bad
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) bad.le]
  unfold F rate
  rw [integral_finset_sum _ int,Real.exp_nat_mul]
  simp_rw [integral]
  rw [← sum_mul,total,one_mul]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ p.le (tilt lo hi) n)

theorem sketch (hn : 0 < n) (C : I → Vec V) (ha : 0 < a) (hb : a ≤ 1) :
    iid V n {r | ¬((1-a)*frob C ≤ score r C ∧ score r C ≤ (1+a)*frob C)} ≤ 2*rate n a := by
  have lower := one_tail hn C (a := -a) (by linarith) (by linarith)
  rw [show rate n (-a) = rate n a by simp [rate]] at lower
  rw [two_mul]
  apply le_trans _ ((measure_union_le _ _).trans
    (add_le_add lower (one_tail hn C (by linarith) hb)))
  apply measure_mono
  intro r bad
  rcases not_and_or.mp bad with h|h
  · left
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha)
      (sub_neg.mpr (by rw [← sub_eq_add_neg]; exact not_le.mp h))
  right
  exact mul_pos ha (sub_pos.mpr (not_le.mp h))
end
end Papers.MatrixQueries
