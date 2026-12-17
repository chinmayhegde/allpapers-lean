import Papers.SingleIndex.SignCube
open Real MeasureTheory Module Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex
open Process Symmetry Sampling Gaussian

/-- Normalized rows vᵢ = xᵢ/√pᵢ on the support of the sampling law.
For leverage sampling of an isometry one can take b = √d. -/
structure Rows (I E : Type) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  p : I → ℝ
  pos : ∀ i, 0 < p i
  prob : ∑ i, p i = 1
  v : I → E
  b : ℝ
  bp : 0 < b
  cap : ∀ i, ‖v i‖ ≤ b
  iso : ∀ x : E, ∑ i, p i * ⟪v i,x⟫^2 = ‖x‖^2

namespace Rows
variable {I E W : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Rows I E) {m : ℕ} {R L : ℝ}

def q (i : I) := √(X.p i)

omit [FiniteDimensional ℝ E] in
theorem qp (i : I) : 0 < X.q i := Real.sqrt_pos.mpr (X.pos _)
omit [FiniteDimensional ℝ E] in
theorem pn (i : I) : 0 ≤ X.p i := (X.pos _).le
omit [FiniteDimensional ℝ E] in
theorem mn (s : Sample m I) : 0 ≤ mass X.p s := prod_nonneg fun _ _ => X.pn _
omit [FiniteDimensional ℝ E] in
theorem normed (m : ℕ) : ∑ s : Sample m I, mass X.p s = 1 := Sampling.normalized X.prob

def matrix (s : Sample m I) : E →L[ℝ] V (Fin m) := LinearMap.toContinuousLinearMap {
  toFun x := vec (fun j => ⟪X.v (s j),x⟫)
  map_add' x y := by apply PiLp.ext; intro i; simp [inner_add_right]
  map_smul' c x := by apply PiLp.ext; intro i; simp [real_inner_smul_right] }

theorem row (s : Sample m I) (j : Fin m) (x : E) : X.matrix s x j = ⟪X.v (s j),x⟫ := rfl

omit [FiniteDimensional ℝ E] in
theorem entry {x : E} (hx : ‖x‖ ≤ R) (i : I) : |⟪X.v i,x⟫| ≤ X.b * R :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (X.cap _) hx (norm_nonneg _) X.bp.le)

def design (s : Sample m I) (w : W → E) (hR : 0 < R) (hw : ∀ x, ‖w x‖ ≤ R) :
    Design (Fin m) E W where
  A := X.matrix s
  q i := X.q (s i)
  pos _ := X.qp _
  R := R
  M := X.b * R
  nonneg := mul_nonneg X.bp.le hR.le
  w := w
  ball := hw
  row x _ := X.entry (hw x) _

def pred (f : FunctionClass L) (x : E) (i : I) := f.f (X.q i * ⟪X.v i,x⟫) / X.q i
def loss (w : W → E) (f g : FunctionClass L) (x : W × W) (i : I) :=
  (X.pred f (w x.1) i - X.pred g (w x.2) i)^2

omit [FiniteDimensional ℝ E] in
theorem pred_le (hL : 0 < L) (f : FunctionClass L) {x : E} (hx : ‖x‖ ≤ R) (i : I) :
    |X.pred f x i| ≤ L*(X.b*R) := by
  have hp := X.qp i
  have h := f.lip (X.q i * ⟪X.v i,x⟫) 0
  rw [f.zero,sub_zero,sub_zero,abs_mul,abs_of_pos hp] at h
  rw [pred,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [h,mul_le_mul_of_nonneg_left (X.entry hx i) (show 0 ≤ L*X.q i by positivity)]

omit [FiniteDimensional ℝ E] in
theorem loss_le (w : W → E) (hw : ∀ x, ‖w x‖ ≤ R) (hL : 0 < L)
    (f g : FunctionClass L) (x : W × W) (i : I) :
    |X.loss w f g x i| ≤ (2*L*(X.b*R))^2 := by
  rw [loss,abs_of_nonneg (sq_nonneg _),← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  linarith only [abs_sub (X.pred f (w x.1) i) (X.pred g (w x.2) i),
    X.pred_le hL f (hw x.1) i,X.pred_le hL g (hw x.2) i]

def K (m : ℕ) := 1312 * entropyCost (4*X.b) m (finrank ℝ E)

omit [FiniteDimensional ℝ E] in
theorem K_nonneg (m : ℕ) : 0 ≤ X.K m := by
  have h := X.bp
  have h' : 0 ≤ log ((finrank ℝ E:ℝ)+1) := log_nonneg (by simp)
  unfold K entropyCost
  positivity

def rms (m : ℕ) := √(∑ s : Sample m I, mass X.p s * ‖X.matrix s‖^2)

theorem first_le (m : ℕ) : ∑ s : Sample m I, mass X.p s * ‖X.matrix s‖ ≤ X.rms m := by
  have h : (∑ s : Sample m I, mass X.p s * ‖X.matrix s‖)^2 ≤
      ∑ s : Sample m I, mass X.p s * ‖X.matrix s‖^2 := by
    simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
      (p := fun s => ‖X.matrix s‖) (fun s _ => X.mn s) (X.normed m) (fun s _ => norm_nonneg _)
  exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt h)

variable [Nonempty W] [MeasurableSpace E] [BorelSpace E] [NeZero m]

/-- Bound the unconditional first moment by the root mean square of the
sampled operator norm. No truncation or conditioning event is needed. -/
theorem fixed_first (w : W → E) (hw : ∀ x, ‖w x‖ ≤ R) (hR : 0 < R) (hL : 0 < L)
    (f : FunctionClass L) :
    ∑ s : Sample m I, mass X.p s * Symmetry.deviation X.p (X.loss w f f) s ≤
      2 * (X.K m * L^2 * R^2) * X.rms m := by
  let C := X.K m * L^2 * R^2
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (X.K_nonneg m) (sq_nonneg _)) (sq_nonneg _)
  refine (transfer X.pn X.prob (X.loss_le w hw hL f f)
    (fun s : Sample m I => C*‖X.matrix s‖) ?_).trans ?_
  swap
  · simp_rw [mul_left_comm (mass X.p _) C]
    rw [← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (X.first_le m) (by positivity)
  intro s
  let D := X.design s w hR hw
  obtain ⟨hi,h⟩ := D.fixed_rows (fun j => X.v (s j)) (X.row s) X.bp (fun _ => X.cap _)
    hR hL symmetric independent f
  refine ⟨hi,h.trans_eq ?_⟩
  simp only [Design.weightCost,entropyCost,K,C,D,design,Fintype.card_fin]
  ring

end Rows
end Papers.SingleIndex
