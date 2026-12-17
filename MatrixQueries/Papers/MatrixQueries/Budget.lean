import Papers.MatrixQueries.Loop
open Real Finset
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
  {n m t r q d : ℕ} [NeZero r] {ε δ M : ℝ}

def tests (r t : ℕ) := ((r:ℝ)+1)^t*r

def riskSum (k r n q m t d : ℕ) (ε : ℝ) :=
  t*(r*(2*risk n (ε/16)) + k*risk (n*r) (ε/16)) + (r+1:ℝ)^t * cost r q m d ε

/-- Four separate allocations for false rejection, missed distant
candidates, missed representatives and erroneous left estimates. -/
theorem risk_sum {k : ℕ} (hk : 0 < k) (he : 0 < ε) (hd : 0 < d)
    (hq : 0 < q) (ht : 0 < t) (hp : 0 < δ)
    (per : 32*log (4*((t:ℝ)*r)/(δ/4))/(ε/16)^2 ≤ n)
    (total : 32*log (4*((t:ℝ)*k)/(δ/4))/(ε/16)^2 ≤ (n:ℝ)*r)
    (draw : d*log (4*tests r t/δ) ≤ q)
    (left : 32*log (4*(tests r t*q)/(δ/4))/(ε/16)^2 ≤ m) :
    riskSum k r n q m t d ε < δ := by
  have hr := NeZero.pos r
  have a : 0 < ε/16 := by positivity
  have b : 0 < δ/4 := by positivity
  have l := risk_budget a b (by positivity) per
  have v := risk_budget a b (k := (t:ℝ)*k) (by positivity) (n := n*r)
    (by rw [Nat.cast_mul]; exact total)
  have htst : 0 < tests r t := by unfold tests; positivity
  have w := risk_budget a b (by positivity) left
  have miss : tests r t * exp (-(q*(d:ℝ)⁻¹)) ≤ δ/4 := by
    have j : log (4*tests r t/δ) ≤ q*(d:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]; exact draw
    have y := exp_le_exp.mpr (neg_le_neg j)
    rw [exp_neg (log _),exp_log (by positivity)] at y
    refine (mul_le_mul_of_nonneg_left y htst.le).trans_eq ?_
    field_simp; ring
  unfold riskSum cost
  unfold tests at miss w
  linarith only [l,v,w,miss,hp]

theorem budget (P : Finset J) (C : J → I → V → ℝ) (best : J) (hb : best ∈ P)
    (hM : error (C best) ≤ M) (he : 0 < ε) (hu : ε ≤ 1)
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (ht : 0 < t)
    (small : P.card < d^t) (hp : 0 < δ)
    (per : 32*log (4*((t:ℝ)*r)/(δ/4))/(ε/16)^2 ≤ n)
    (total : 32*log (4*((t:ℝ)*P.card)/(δ/4))/(ε/16)^2 ≤ (n:ℝ)*r)
    (draw : d*log (4*tests r t/δ) ≤ q)
    (left : 32*log (4*(tests r t*q)/(δ/4))/(ε/16)^2 ≤ m) :
    prob (fun p : (Fin t → Batch V r n) × Coins J I q m t =>
      ¬Success P C ε M (run C p.1 ε M p.2 t P)) < δ := by
  exact lt_of_le_of_lt (theorem3 P C best hb hM he hu hd hm hn hq small)
    (risk_sum (card_pos.mpr ⟨_,hb⟩) he hd hq ht hp per total draw left)

end
end Papers.MatrixQueries.Sign.Adaptive
