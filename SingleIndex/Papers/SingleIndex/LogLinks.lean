import Papers.SingleIndex.LinkEntropy
import Papers.SingleIndex.Decomposition
import Papers.SingleIndex.Products

/-! A direct embedding of the original link class. On either half-line,
write x = a (exp(C |t|) - 1) and divide the response by a+x. The encoded
functions are Lipschitz in t. This avoids interpolating quantized values. -/
open Real MeasureTheory
noncomputable section
namespace Papers.SingleIndex.LogLinks
open Process
variable {L a C : ℝ}

def grid (a C t : ℝ) := a * (exp (C*|t|) - 1)

theorem shift (a C t : ℝ) : a + grid a C t = a * exp (C*|t|) := by unfold grid; ring

theorem positive (ha : 0 < a) (hC : 0 < C) (t : ℝ) : 0 ≤ grid a C t :=
  mul_nonneg ha.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

theorem slope (ha : 0 < a) (hC : 0 < C) {t s : ℝ} (h : |s| ≤ |t|) :
    grid a C s ≤ grid a C t ∧
      grid a C t - grid a C s ≤ (a+grid a C t) * (C*(|t|-|s|)) := by
  constructor
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hC.le)) le_rfl) ha.le
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (C*|s| - C*|t|))
    (show 0 ≤ a * exp (C*|t|) by positivity)
  rw [mul_assoc a _ (exp (C*|s| - C*|t|)), ← exp_add, show C*|t| + (C*|s| - C*|t|) = C*|s| by ring] at hu
  unfold grid
  linarith

def ratio (f : FunctionClass L) (b : Bool) (a x : ℝ) :=
  f.f (Link.direction b * x) / (a+x)

theorem ratio_bound (f : FunctionClass L) (b : Bool) (ha : 0 < a) (hL : 0 < L)
    {x : ℝ} (hx : 0 ≤ x) : |ratio f b a x| ≤ L := by
  have h := f.lip (Link.direction b*x) 0
  rw [f.zero,sub_zero,sub_zero,abs_mul,Link.direction_abs,one_mul,abs_of_nonneg hx] at h
  unfold ratio
  rw [abs_div,abs_of_pos (by positivity : 0 < a+x)]
  exact (div_le_iff₀ (by positivity : 0 < a+x)).mpr (by nlinarith)

theorem ratio_lip (f : FunctionClass L) (b : Bool) (ha : 0 < a) (hL : 0 < L)
    {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    (a+x) * |ratio f b a x - ratio f b a y| ≤ 2*L*(x-y) := by
  have hx := hy.trans h
  have hf := f.lip (Link.direction b*x) (Link.direction b*y)
  rw [← mul_sub,abs_mul,Link.direction_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr h)] at hf
  have h₁ : (a+x) * (ratio f b a x - ratio f b a y) =
      (f.f (Link.direction b*x) - f.f (Link.direction b*y)) - (x-y)*ratio f b a y := by
    unfold ratio
    field_simp
    ring
  nth_rw 1 [← abs_of_pos (by positivity : 0 < a+x)]
  rw [← abs_mul,h₁]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [mul_le_mul_of_nonneg_left (ratio_bound f b ha hL hy) (sub_nonneg.mpr h)]

def encode (f : FunctionClass L) (b : Bool) (ha : 0 < a) (hL : 0 < L) (hC : 0 < C) : Link where
  f t := ratio f b a (grid a C t) / (2*L*C)
  zero := by simp [grid,ratio,f.zero]
  lip t s := by
    suffices h : ∀ u v : ℝ, |v| ≤ |u| →
        |ratio f b a (grid a C u) / (2*L*C) - ratio f b a (grid a C v) / (2*L*C)| ≤ |u-v| by
      rcases le_total |s| |t| with h'|h'
      · exact h t s h'
      rw [abs_sub_comm,abs_sub_comm t]
      exact h s t h'
    intro u v huv
    obtain ⟨h₁,h₂⟩ := slope ha hC huv
    have hp := positive ha hC u
    have h₃ := ratio_lip f b ha hL (positive ha hC v) h₁
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*L*C),
      div_le_iff₀ (by positivity : 0 < 2*L*C)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a + grid a C u)
    exact h₃.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*L)).trans
      (by have h' := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub u v)
            (show 0 ≤ (a+grid a C u)*(2*L*C) by positivity)
          linarith))

def image (ha : 0 < a) (hL : 0 < L) (hC : 0 < C) (f : FunctionClass L) : Link × Link :=
  (encode f true ha hL hC, encode f false ha hL hC)

def both := Link.metric.tensor Link.metric

theorem recover (ha : 0 < a) (hL : 0 < L) (hC : 0 < C) (f g : FunctionClass L) {x : ℝ}
    (hx : |x| ≤ a*(exp C - 1)) :
    |f.f x - g.f x| ≤ (a+|x|)*(2*L*C) *
      both.d (image ha hL hC f) (image ha hL hC g) := by
  let t := log ((a+|x|)/a) / C
  have hp : 0 < (a+|x|)/a := by positivity
  have hn : 0 ≤ t := div_nonneg (log_nonneg ((le_div_iff₀ ha).mpr (by simp))) hC.le
  have ht : |t| ≤ 1 := by
    rw [abs_of_nonneg hn]
    exact (div_le_iff₀ hC).mpr (by
      rw [one_mul,log_le_iff_le_exp hp]
      exact (div_le_iff₀ ha).mpr (by linarith))
  have he : grid a C t = |x| := by
    unfold grid t
    rw [abs_of_nonneg hn,mul_div_cancel₀ _ hC.ne', exp_log hp]
    field_simp
  let b := decide (0 ≤ x)
  have hb : Link.direction b * |x| = x := by
    rcases le_or_gt 0 x with h|h
    · simp [Link.direction,b,h,abs_of_nonneg h]
    simp [Link.direction,b,not_le.mpr h,abs_of_neg h]
  have h₁ := Link.le_gap (encode f b ha hL hC) (encode g b ha hL hC) ht
  have h₂ : Link.gap (encode f b ha hL hC) (encode g b ha hL hC) ≤
      both.d (image ha hL hC f) (image ha hL hC g) := by
    cases b
    · exact le_add_of_nonneg_left (Link.gap_nonneg _ _)
    exact le_add_of_nonneg_right (Link.gap_nonneg _ _)
  have h := h₁.trans h₂
  simp only [encode,ratio,he,hb, ← sub_div,abs_div] at h
  rw [abs_of_pos (by positivity : 0 < a+|x|),abs_of_pos (by positivity : 0 < 2*L*C),
    div_le_iff₀ (by positivity : 0 < 2*L*C),div_le_iff₀ (by positivity : 0 < a+|x|)] at h
  exact h.trans_eq (by ring)

end Papers.SingleIndex.LogLinks
