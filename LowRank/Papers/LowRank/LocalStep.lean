import Papers.LowRank.Sandwich

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

omit [DecidableEq V] in
theorem flat_square (D : Mat) :
    flat D ⬝ᵥ flat D = ‖columns D‖^2 := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  change D j i * D j i = ‖D j i‖^2
  rw [Real.norm_eq_abs,sq_abs,sq]

omit [DecidableEq V] in
theorem trace_pair (D G : Mat) (h : D.IsHermitian) :
    (D*G).trace = ⟪columns D,columns G⟫_ℝ := by
  have e (i j : V) : D i j = D j i := by
    simpa using congrArg (fun B : Mat => B j i) h.eq
  simp only [trace,diag_apply,mul_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [e i j]
  simp [columns,mul_comm]

theorem score_strong (C : Mat) {A B : Mat} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : Window A a b) (y : Window B a b) :
    1/b^2 * ‖columns A - columns B‖^2 ≤
      ⟪columns A - columns B,columns (precisionScore C A) - columns (precisionScore C B)⟫_ℝ := by
  have h := (likelihood_remainder C ha hb x y).1
  have k := (likelihood_remainder C ha hb y x).1
  have u := (x.positive ha).isHermitian
  have v := (y.positive ha).isHermitian
  rw [flat_square,trace_pair _ _ (v.sub u),map_sub,norm_sub_rev,← neg_sub (columns A) (columns B),inner_neg_left] at h
  rw [flat_square,trace_pair _ _ (u.sub v),map_sub] at k
  rw [inner_sub_right]
  linarith

omit [DecidableEq V] in
theorem project_difference (J : Submodule ℝ E) (x y : Columns V E) :
    ‖compress J x - compress J y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  have h := project_le J (x i-y i)
  rw [map_sub] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

def localScore (C S X Z U A : Mat) :=
  compress (joint (columns X) (columns Z) (columns U)) (columns (precisionScore C (S+A)))

/-- Tail comparison needed only while the input is in the spectral interval.
It is stronger than the residual approximation in Definition 2. -/
def TailStep (C S X Z U : Mat) (η ν : ℝ) : Prop :=
  ‖columns Z-columns U‖ ≤ ν * ‖columns X-η • localScore C S X Z U X-columns U‖

theorem precision_step (C S X Z U : Mat) {a b η ν q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η) (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (rate : 1+(1/a^2)^2*η^2-2*(1/b^2)*η ≤ q^2)
    (x : Window (S+X) a b) (u : Window (S+U) a b)
    (tail : TailStep C S X Z U η ν) :
    ‖columns Z-columns U‖ ≤ ν*q*‖columns X-columns U‖ +
      ν*η*‖localScore C S X Z U U‖ := by
  have s := score_strong C ha hb x u
  have l := score_smooth C ha x u
  rw [map_add,map_add,add_sub_add_left_eq_sub] at s l
  refine maple hη hν hq rate ?_ ((project_difference _ _ _).trans l) tail
  let J := joint (columns X) (columns Z) (columns U)
  have jx : col (columns X) ≤ J := le_sup_left.trans le_sup_left
  have ju : col (columns U) ≤ J := le_sup_right
  have mem : ∀ i, (columns X-columns U) i ∈ J :=
    fun i => J.sub_mem (jx (col_mem _ i)) (ju (col_mem _ i))
  unfold localScore
  rw [real_inner_comm,inner_sub_left,compress_inner J _ _ mem,compress_inner J _ _ mem,
    ← inner_sub_left,real_inner_comm]
  exact s

end
end Papers.LowRank
