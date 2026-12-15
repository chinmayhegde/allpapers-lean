import Papers.Graph.Path
import Papers.Graph.Growth.Balance
import Papers.Graph.Growth.Operations
import Papers.Graph.Growth.Fast
import Papers.Graph.Growth.Total
import Papers.Graph.Growth.Invoice
import Papers.Graph.Growth.Noiseless
import Papers.Graph.Growth.IID
import Papers.Graph.Growth.Complexity
import Papers.Graph.Growth.Recovery
import Papers.Graph.Schedule
import Papers.Graph.Exact
import Papers.Graph.Sampling
import Papers.Graph.Certified
import Papers.Graph.Reactivation
import Papers.Core

open scoped InnerProductSpace
namespace Papers.Graph
/-- PCSF-TAIL, the binary search exit. Costs are for the two bracketing forests.
L and R denote their uncovered prizes. -/
theorem bracket {ν C δ ε l r cl cr L R opt : ℝ}
    (hν : 2 < ν) (hl : 0 ≤ l) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hc : 0 ≤ cl) (hc' : cl ≤ 2*C) (hcR : ν*C ≤ cr) (hp : 0 ≤ R)
    (gl : l*cl + 2*L ≤ 2*l*C + 2*opt)
    (gr : r*cr + 2*R ≤ 2*r*C + 2*opt)
    (width : l ≤ r+ε) (tol : ε*C ≤ δ*opt) :
    cl ≤ ν*C ∧ L ≤ (1+2/(ν-2)+δ)*opt := by
  have bound : r*C ≤ 2/(ν-2)*opt := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hν)]
    linarith only [gr,hp,mul_le_mul_of_nonneg_left hcR hr]
  constructor
  · nlinarith
  · linarith only [gl,bound,tol,mul_nonneg hl hc,mul_le_mul_of_nonneg_right width hC]

theorem middle {l c C L opt : ℝ} (hl : 0 ≤ l) (hc : 2*C ≤ c)
    (gw : l*c+2*L ≤ 2*l*C+2*opt) : L ≤ opt := by
  nlinarith
end Papers.Graph
