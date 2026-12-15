import Papers.SingleIndex.Regression
import Papers.SingleIndex.LeverageLaw

open Real MeasureTheory
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Papers.SingleIndex.Frame
open Sampling Symmetry Learner Process

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : Frame I E) {L ε : ℝ}

/-- Predictions on the unscaled matrix, before subsampling. -/
def predict (f : FunctionClass L) (w : E) (i : I) := f.f ⟪F.x i,w⟫

theorem out_eq (f : FunctionClass L) (w : E) : F.rows.out f w = F.predict f w := by
  funext i
  exact congrArg f.f (F.recover i w)

variable [MeasurableSpace E] [BorelSpace E] {m : ℕ} [NeZero m]

/-- Fixed-link guarantee. Set the penalty to ε/6 to give additive
error ε‖u‖². The comparator u need not minimize the population loss. -/
theorem fixed_guarantee (f : FunctionClass L) (y : I → ℝ) (u : E)
    (v : Sample m I → E) (hL : 0 < L) (he : 0 < ε)
    (size : 2*F.rows.K m*L^2*(√(m:ℝ) + 2*F.rows.K m) ≤ (9/1000)*m*(ε/6))
    (opt : ∀ s, sketch F.p s (F.predict f (v s)) y + (ε/6)*‖v s‖^2 ≤
      sketch F.p s (F.predict f u) y + (ε/6)*‖u‖^2) :
    (∑ s, if 10002*cost (F.predict f u) y + ε*‖u‖^2 < cost (F.predict f (v s)) y
      then mass F.p s else 0) ≤ 1/100 := by
  have h := F.rows.fixed_erm f y u v hL (by positivity : 0 < ε/6) size
    (by simp only [F.out_eq]; exact opt)
  simp only [Rows.risk,id_eq,F.out_eq,show 6*(ε/6) = ε by ring,
    show (1:ℝ)/1000 + 9/1000 = 1/100 by norm_num] at h
  exact h

/-- Joint guarantee. The minimization ranges over all normalized L-Lipschitz
links and all weights. Only the displayed scalar sample condition is needed. -/
theorem joint_guarantee (y : I → ℝ) (g : FunctionClass L) (u : E)
    (f : Sample m I → FunctionClass L) (v : Sample m I → E)
    (hL : 0 < L) (he : 0 < ε) {r η : ℝ} (hr : 0 < r) (heta : 0 < η)
    (size : 2*L^2*F.rows.budget m r η ≤ (9/1000)*m*(ε/6))
    (opt : ∀ s, sketch F.p s (F.predict (f s) (v s)) y + (ε/6)*‖v s‖^2 ≤
      sketch F.p s (F.predict g u) y + (ε/6)*‖u‖^2) :
    (∑ s, if 10002*cost (F.predict g u) y + ε*‖u‖^2 < cost (F.predict (f s) (v s)) y
      then mass F.p s else 0) ≤ 1/100 := by
  have h := F.rows.joint_erm Prod.fst Prod.snd y (g,u) (fun s => (f s,v s))
    hL (by positivity : 0 < ε/6) F.window hr heta size
    (by simp only [F.out_eq]; exact opt)
  simp only [Rows.risk,F.out_eq,show 6*(ε/6) = ε by ring,
    show (1:ℝ)/1000 + 9/1000 = 1/100 by norm_num] at h
  exact h

end Papers.SingleIndex.Frame
