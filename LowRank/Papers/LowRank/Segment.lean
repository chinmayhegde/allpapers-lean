import Papers.LowRank.Hessian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

open Matrix Set
open scoped Matrix.L2OpNorm
namespace Papers.LowRank
noncomputable section

theorem unit_remainder {f g h : ℝ → ℝ} {c : ℝ}
    (df : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (lo : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ h t) :
    c/2 ≤ f 1 - f 0 - g 0 := by
  let F := fun t => f t - c/2*t^2
  let G := fun t => g t - c*t
  have dF (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    unfold F G
    convert (df t ht).sub (((hasDerivAt_id' t).pow 2).const_mul (c/2)) using 1
    ring
  have dG (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt G (h t-c) t := by
    simpa [G] using (dg t ht).sub ((hasDerivAt_id' t).const_mul c)
  have hc : ConvexOn ℝ (Icc (0 : ℝ) 1) F := convexOn_of_hasDerivWithinAt2_nonneg
    (convex_Icc _ _) (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (dG t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (lo t (interior_subset ht)))
  have a := hc.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one (dF 0 (left_mem_Icc.mpr zero_le_one))
  simp [slope_def_field,F,G] at a
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

def Window (A : Mat) (a b : ℝ) : Prop :=
  (A - a • 1).PosSemidef ∧ (b • 1 - A).PosSemidef

theorem Window.positive {A : Mat} {a b : ℝ} (w : Window A a b) (ha : 0 < a) :
    A.PosDef := by
  have h : (a • (1 : Mat)).PosDef := by
    have he : a • (1 : Mat) = diagonal (fun _ => a) := by
      ext i j
      simp [Matrix.one_apply, diagonal_apply]
    rw [he]
    exact PosDef.diagonal (fun _ => ha)
  simpa using PosDef.posSemidef_add w.1 h

theorem Window.segment {A B : Mat} {a b t : ℝ} (x : Window A a b) (y : Window B a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : Window (A + t • (B-A)) a b := by
  constructor
  · convert (psd_scale x.1 (sub_nonneg.mpr ht.2)).add (psd_scale y.1 ht.1) using 1
    module
  · convert (psd_scale x.2 (sub_nonneg.mpr ht.2)).add (psd_scale y.2 ht.1) using 1
    module

/-- Mixed trace derivative specialized to a symmetric direction. -/
theorem score_trace_deriv (C D A : Mat) (ha : A.PosDef) :
    HasDerivAt (fun t : ℝ => (D * precisionScore C (A + t • D)).trace)
      (D * (A⁻¹ * D * A⁻¹)).trace 0 := by
  let T : Mat →L[ℝ] ℝ := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  exact T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((precisionScore_deriv C D A ha.isUnit).const_mul D)

def flat (D : Mat) (i : ι × ι) := D i.1 i.2

theorem information_quadratic (A D : Mat) (hp : A.PosDef) (hd : D.IsHermitian) :
    (D * (A⁻¹ * D * A⁻¹)).trace = flat D ⬝ᵥ (information A *ᵥ flat D) := by
  rw [dotProduct,Fintype.sum_prod_type]
  simp only [trace, diag_apply, Matrix.mul_apply (M := D)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : D j i = D i j := by simpa using congrArg (fun B : Mat => B i j) hd.eq
  rw [he,information_action A D hp]
  rfl

theorem second_bounds {A D : Mat} {a b : ℝ} (w : Window A a b) (ha : 0 < a)
    (hb : 0 < b) (hd : D.IsHermitian) :
    1/b^2 * (flat D ⬝ᵥ flat D) ≤ (D * (A⁻¹ * D * A⁻¹)).trace ∧
    (D * (A⁻¹ * D * A⁻¹)).trace ≤ 1/a^2 * (flat D ⬝ᵥ flat D) := by
  have hp := w.positive ha
  rw [information_quadratic _ _ hp hd]
  obtain ⟨p,q⟩ := information_bounds hp ha hb w.1 w.2
  simpa [sub_mulVec, smul_mulVec_assoc, dotProduct_sub, dotProduct_smul] using
    And.intro (p.2 (flat D)) (q.2 (flat D))

/-- Translate a directional computation at zero to any point of the segment. -/
theorem shift_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (A D : E) (t z : ℝ)
    (h : HasDerivAt (fun s : ℝ => F (A + t • D + s • D)) z 0) :
    HasDerivAt (fun s : ℝ => F (A + s • D)) z t := by
  have k := h.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  simpa only [Function.comp_def, add_assoc A, ← add_smul,
    add_sub_cancel, add_sub_cancel_left, mul_one] using k

/-- Definition 1 on a spectral interval, uniformly over symmetric endpoints.
No rank restriction and no curvature hypothesis outside the interval. -/
theorem likelihood_remainder (C : Mat) {A B : Mat} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (x : Window A a b) (y : Window B a b) :
    let d := B-A
    let q := flat d ⬝ᵥ flat d
    let r := likelihood C B - likelihood C A - (d * precisionScore C A).trace
    (1/b^2)/2*q ≤ r ∧ r ≤ (1/a^2)/2*q := by
  intro d q r
  let X := fun t : ℝ => A + t • d
  let f := fun t => likelihood C (X t)
  let g := fun t => (d * precisionScore C (X t)).trace
  let h := fun t => (d * ((X t)⁻¹ * d * (X t)⁻¹)).trace
  have hw (t) (ht : t ∈ Icc (0 : ℝ) 1) : Window (X t) a b := x.segment y ht
  have df (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g t) t :=
    shift_line (likelihood C) A d t _ (likelihood_deriv C d (X t)
      (isUnit_iff_ne_zero.mpr ((hw t ht).positive ha).det_pos.ne'))
  have dg (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (h t) t :=
    shift_line (fun M => (d * precisionScore C M).trace) A d t _
      (score_trace_deriv C d (X t) ((hw t ht).positive ha))
  have hd : d.IsHermitian := (y.positive ha).isHermitian.sub (x.positive ha).isHermitian
  have l := unit_remainder df dg (fun t ht => (second_bounds (hw t ht) ha hb hd).1)
  have u := unit_remainder (fun t ht => (df t ht).neg) (fun t ht => (dg t ht).neg)
    (fun t ht => neg_le_neg (second_bounds (hw t ht) ha hb hd).2)
  have eq : r = f 1 - f 0 - g 0 := by simp [r,f,g,X,d]
  rw [eq]
  unfold q
  constructor <;> linarith only [l,u]

end
end Papers.LowRank
