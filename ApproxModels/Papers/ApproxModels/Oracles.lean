import Papers.ApproxModels.Budgets
import Papers.ApproxModels.Threshold

open Real Finset Papers.Graph
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

/-- The head must compare against the target joined with the tail, not
only against the target. Use the harmonic number at twice the sparsity. -/
def inflation (s : ℕ) (B : ℝ) := (⌈harmonicSum (s+s)⌉₊ : ℝ)*(3*B)

def headMap [NeZero h] (s : ℕ) (B : ℝ) (X : Vec (Grid h w)) :=
  greedy (fun v => X v ^ 2) (3*B) (s+s)

theorem head_ok [NeZero h] (cap : s+s ≤ h) {B : ℝ} (hb : 0 ≤ B) :
    selector (joins (model s (2*B)) (model s B)) (model (s+s) (inflation s B))
      (1/2) (headMap (h := h) (w := w) s B) := by
  intro X
  refine ⟨greedy_member _ _ cap (by positivity),?_⟩
  rintro S hS
  obtain ⟨_,⟨Q,b,rfl⟩,sub⟩ := theorem24 cap hS
  rw [show 2*B+B = 3*B by ring] at b
  have hi := half_mass (fun v => X v ^ 2) (3*B) (fun _ => sq_nonneg _) Q b
  have mono := Papers.Graph.monotone sub X
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,energy,energy,headMap]
  rw [energy,energy] at mono
  unfold value at hi
  linarith only [hi,mono,show 0 ≤ ∑ i ∈ S, X i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

theorem residual_two (X : Vec (Grid h w)) (Q : Paths s h w) :
    residual X 2 Q = ‖X-mask (sites Q) X‖ := by
  unfold residual
  rw [← one_div,← sqrt_eq_rpow,← sqrt_sq (norm_nonneg (X-mask (sites Q) X)),
    PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

/-- A solver is constructed independently for each input. Fix c=4 and
δ=2 in Corollary 35 to obtain d=2 and a norm factor of two. -/
theorem tail_exists (hh : 0 < h) (seed : Paths s h w) {B : ℝ} (hb : 0 ≤ B) :
    ∃ T : Vec (Grid h w) → Finset (Grid h w),
      truncator (model s B) (model s (2*B)) 2 T ∧
      ∀ X, ∃ O : ℝ → Paths s h w, Solver (weights X 2) O ∧
        T X = sites (tailApprox (weights X 2) O B 2 2 (smallest (weights X 2))) := by
  choose O sol using fun X : Vec (Grid h w) => exists_solver seed (weights X 2)
  let T := fun X : Vec (Grid h w) =>
    tailApprox (weights X 2) (O X) B 2 2 (smallest (weights X 2))
  refine ⟨fun X => sites (T X),?_,fun X => ⟨_,sol X,rfl⟩⟩
  intro X
  have ok (R : Paths s h w) (hr : emd R ≤ B) :
      emd (T X) ≤ 2*B ∧ ‖X-mask (sites (T X)) X‖ ≤ 2*‖X-mask (sites R) X‖ := by
    have v := tail_oracle X (by norm_num : (1:ℝ) ≤ 2) (sol X) hh hb (by norm_num : (0:ℝ) < 2)
      (by norm_num : (2:ℝ) < 4-1) R hr
    have root : (4:ℝ)^((2:ℝ)⁻¹) = 2 := by
      rw [← one_div,← sqrt_eq_rpow]; exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    dsimp only at v
    rw [show (1:ℝ)+1/(4-2-1) = 2 by norm_num,root,residual_two,residual_two] at v
    exact v
  let flat : Paths s h w := fun _ => seed 0
  have zero : emd flat = 0 := by simp [flat,emd,cost,travel]
  refine ⟨⟨_,⟨T X,(ok flat (zero.le.trans hb)).1,rfl⟩,Subset.refl _⟩,?_⟩
  rintro _ ⟨Q,b,rfl⟩
  exact (ok Q b).2

end
end Papers.ApproxModels.EMD
