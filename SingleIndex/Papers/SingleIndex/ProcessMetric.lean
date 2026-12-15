import Papers.SingleIndex.Bernoulli
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Rows of A have already been divided by qᵢ = √pᵢ. The response vector
uses f(qᵢ (Aw)ᵢ)/qᵢ. Thus the squared differences appearing in the sign
process carry exactly the importance factor 1/pᵢ. -/
open Real MeasureTheory ProbabilityTheory
noncomputable section
namespace Papers.SingleIndex.Process
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev V (I : Type) [Fintype I] := EuclideanSpace ℝ I
def vec (u : I → ℝ) : V I := (WithLp.equiv 2 _).symm u
@[simp] theorem vec_apply (u : I → ℝ) (i : I) : vec u i = u i := rfl

theorem norm_formula (v : V I) : ‖v‖ = √(∑ i, (v i)^2) := by
  simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]

theorem compare {x y : V I} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  rw [norm_formula,norm_formula]
  exact sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2))

theorem factor {x y : V I} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |x i| ≤ c*|y i|) : ‖x‖ ≤ c*‖y‖ := by
  have ht : ‖x‖ ≤ ‖c • y‖ := by
    apply compare
    intro i
    change |x i| ≤ |c * y i|
    rw [abs_mul,abs_of_nonneg hc]
    exact h i
  simpa [norm_smul,abs_of_nonneg hc] using ht

def response (A : E →L[ℝ] V I) (q : I → ℝ) (f : ℝ → ℝ) (x : E) :=
  vec (fun i => f (q i * A x i) / q i)

def polar (A : E →L[ℝ] V I) (x : E) := ‖fun i => A x i‖

theorem polar_le (A : E →L[ℝ] V I) (x : E) (i : I) :
    |A x i| ≤ polar A x := by simpa [polar] using norm_le_pi_norm (fun j => A x j) i

def sqdiff (a b : V I) (i : I) := (a i - b i)^2

variable {A : E →L[ℝ] V I} {L R : ℝ} {q : I → ℝ} {f : ℝ → ℝ}

theorem response_lip (hq : ∀ i, 0 < q i) (hf : ∀ s t, |f s - f t| ≤ L*|s-t|)
    (A : E →L[ℝ] V I) (x y : E) (i : I) :
    |response A q f x i - response A q f y i| ≤ L*|A (x-y) i| := by
  simp only [response,vec_apply, ← sub_div,abs_div,map_sub,PiLp.sub_apply]
  refine (div_le_div_of_nonneg_right (hf _ _) (abs_nonneg _)).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos (hq i)]
  field_simp [ne_of_gt (hq i)]
  ring

theorem response_norm (hq : ∀ i, 0 < q i) (hL : 0 ≤ L)
    (hf : ∀ s t, |f s - f t| ≤ L*|s-t|) (h0 : f 0 = 0)
    (A : E →L[ℝ] V I) {x : E} (hx : ‖x‖ ≤ R) :
    ‖response A q f x‖ ≤ L * (‖A‖*R) := by
  refine (factor (y := A x) hL ?_).trans
    (mul_le_mul_of_nonneg_left ((A.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) hL)
  intro i
  simpa [response,h0] using response_lip hq hf A x 0 i

theorem sum_bound {a b c d : V I} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B) :
    ‖(a-b)+(c-d)‖ ≤ 4*B := by
  linarith only [norm_add_le (a-b) (c-d), norm_sub_le a b,norm_sub_le c d,ha,hb,hc,hd]

theorem diff_id (a b c d : V I) (i : I) :
    |sqdiff a b i - sqdiff c d i| = |((a-b)-(c-d)) i| * |((a-b)+(c-d)) i| := by
  simp only [sqdiff, PiLp.sub_apply, PiLp.add_apply, ← abs_mul]
  congr 1
  ring

theorem product_bound {a b c d : V I} {B U : ℝ} (hu : 0 ≤ U)
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B)
    (h : ∀ i, |((a-b)-(c-d)) i| ≤ U) :
    √(∑ i, (sqdiff a b i - sqdiff c d i)^2) ≤ U * (4*B) := by
  rw [← show ‖vec (fun i => sqdiff a b i - sqdiff c d i)‖ =
      √(∑ i, (sqdiff a b i - sqdiff c d i)^2) by simp only [norm_formula,vec_apply]]
  refine (factor (y := (a-b)+(c-d)) hu ?_).trans
    (mul_le_mul_of_nonneg_left (sum_bound ha hb hc hd) hu)
  intro i
  rw [vec_apply,diff_id]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

def coeff (A : E →L[ℝ] V I) (q : I → ℝ) (f g : ℝ → ℝ) (w : E × E) :=
  sqdiff (response A q f w.1) (response A q g w.2)

/-- Lemma 19 with the square root of the Gram operator norm written as
the operator norm of the normalized design. -/
theorem two_links {g : ℝ → ℝ} (hq : ∀ i, 0 < q i) (hL : 0 ≤ L)
    (hf : ∀ s t, |f s - f t| ≤ L*|s-t|) (h0 : f 0 = 0)
    (hg : ∀ s t, |g s - g t| ≤ L*|s-t|) (hg0 : g 0 = 0)
    (A : E →L[ℝ] V I) (x y : E × E) (hx : ‖x.1‖ ≤ R) (hy : ‖x.2‖ ≤ R)
    (hx' : ‖y.1‖ ≤ R) (hy' : ‖y.2‖ ≤ R) :
    √(∑ i, (coeff A q f g x i - coeff A q f g y i)^2) ≤
      4*L^2*R*‖A‖*(polar A (x.1-y.1) + polar A (x.2-y.2)) := by
  let U := L*(polar A (x.1-y.1) + polar A (x.2-y.2))
  have hu : 0 ≤ U := by unfold U polar; positivity
  have hb {z : E} (h : ‖z‖ ≤ R) := response_norm hq hL hf h0 A h
  have hc {z : E} (h : ‖z‖ ≤ R) := response_norm hq hL hg hg0 A h
  unfold coeff
  refine (product_bound hu (hb hx) (hc hy) (hb hx') (hc hy') ?_).trans_eq (by unfold U; ring)
  intro i
  simp only [PiLp.sub_apply]
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = a-c-(b-d) by intros; ring]
  refine (abs_sub _ _).trans ?_
  unfold U
  rw [mul_add]
  exact add_le_add ((response_lip hq hf A x.1 y.1 i).trans
    (mul_le_mul_of_nonneg_left (polar_le A _ i) hL))
    ((response_lip hq hg A x.2 y.2 i).trans (mul_le_mul_of_nonneg_left (polar_le A _ i) hL))

theorem lemma19 (hq : ∀ i, 0 < q i) (hL : 0 ≤ L)
    (hf : ∀ s t, |f s - f t| ≤ L*|s-t|) (h0 : f 0 = 0)
    (A : E →L[ℝ] V I) (x y : E × E) (hx : ‖x.1‖ ≤ R) (hy : ‖x.2‖ ≤ R)
    (hx' : ‖y.1‖ ≤ R) (hy' : ‖y.2‖ ≤ R) :
    √(∑ i, (coeff A q f f x i - coeff A q f f y i)^2) ≤
      4*L^2*R*‖A‖*(polar A (x.1-y.1) + polar A (x.2-y.2)) :=
  two_links hq hL hf h0 hf h0 A x y hx hy hx' hy'

end Papers.SingleIndex.Process
