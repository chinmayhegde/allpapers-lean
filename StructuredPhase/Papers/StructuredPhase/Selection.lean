import Papers.StructuredPhase.Main

open Papers.Graph Papers.Graph.Normal Finset
noncomputable section
namespace Papers.StructuredPhase
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

/-- Measurements y are already scaled by 1/√m, as in Normal.matrix. -/
def marginal (r : Fin m → V → ℝ) (y : Vec (Fin m)) (j : V) :=
  ∑ i, y i ^ 2 * r i j ^ 2

def pop (x : Vec V) (j : V) := ‖x‖^2 + 2*x j^2

def score (p : ℕ) (d : V → ℝ) (S : Finset V) := ∑ j ∈ S, d j ^ p

/-- p=1 ranks coordinates. p=2 maximizes the sum of the squared block
marginals on unions of k disjoint blocks, equivalent to top k in (8). -/
def Top (D : Finset (Finset V)) (p : ℕ) (d : V → ℝ) (T : Finset V) :=
  T ∈ D ∧ ∀ S ∈ D, score p d S ≤ score p d T

omit [Fintype V] [DecidableEq V] in
theorem top_exists {D : Finset (Finset V)} (h : D.Nonempty) (p : ℕ) (d : V → ℝ) :
    ∃ T, Top D p d T := D.exists_max_image _ h

/-- Appendix D's lower bound fails for a unit signal (1,0) and
population marginals (3,1), even with a positive slack t = 1/10. -/
theorem block_failure :
    Real.sqrt (3^2+1^2) < Real.sqrt 2 * (1-1/10) + 2 := by
  have a : Real.sqrt 2 > 1.4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have b : Real.sqrt (3^2+1^2) < 3.2 := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem pop_one (x : Vec V) (S : Finset V) :
    score 1 (pop x) S = S.card * ‖x‖^2 + 2*‖mask S x‖^2 := by
  simp [score,pop,energy,sum_add_distrib,← mul_sum]

theorem pop_two (x : Vec V) (S : Finset V) :
    score 2 (pop x) S = S.card * ‖x‖^4 + 4*‖x‖^2*‖mask S x‖^2 +
      4*(∑ j ∈ S, x j^4) := by
  unfold score
  simp_rw [show ∀ j, pop x j ^ 2 = ‖x‖^4 + 4*‖x‖^2*x j^2 + 4*x j^4 by
    intro j; unfold pop; ring]
  simp [energy,sum_add_distrib,← mul_sum]

variable {D : Finset (Finset V)} {S T : Finset V} {x : Vec V} {d : V → ℝ} {η : ℝ}

omit [DecidableEq V] in
theorem score_gap {p : ℕ} (sel : Top D p d T) (hs : S ∈ D)
    (h : ∀ U ∈ D, |score p d U - score p (pop x) U| ≤ η) :
    score p (pop x) S - score p (pop x) T ≤ 2*η := by
  linarith only [sel.2 S hs,(abs_le.mp (h S hs)).1,(abs_le.mp (h T sel.1)).2]

theorem sparse_capture (sel : Top D 1 d T) (hs : S ∈ D) (hx : x ∈ coord S)
    (size : S.card = T.card) (h : ∀ j, |d j - pop x j| ≤ η) :
    ‖x‖^2 - ‖mask T x‖^2 ≤ S.card * η := by
  have b (U : Finset V) : |score 1 d U - score 1 (pop x) U| ≤ U.card * η := by
    simp only [score,pow_one,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s := U) (fun j _ => h j))
  have l := (abs_le.mp (b S)).1
  have u := (abs_le.mp (b T)).2
  rw [pop_one,fixed hx] at l
  rw [pop_one,← size] at u
  linarith only [l,u,sel.2 S hs]

theorem block_capture (sel : Top D 2 d T) (hs : S ∈ D) (hx : x ∈ coord S)
    (size : S.card = T.card) (pos : 0 < ‖x‖)
    (h : ∀ U ∈ D, |score 2 d U - score 2 (pop x) U| ≤ 2*‖x‖^2 * η) :
    ‖x‖^2 - ‖mask T x‖^2 ≤ η := by
  have b := score_gap sel hs h
  rw [pop_two,pop_two,← size,fixed hx] at b
  have f : ∑ j ∈ T, x j^4 ≤ ∑ j ∈ S, x j^4 := by
    have e : ∑ j ∈ S, x j^4 = ∑ j, x j^4 :=
      sum_subset (subset_univ _) (fun j _ hj => by simp [hx j hj])
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*‖x‖^2 by positivity)
  linarith only [b,f]

end Papers.StructuredPhase
