import Papers.SingleIndex.Grid
import Papers.SingleIndex.ClassBound

open Real Set MeasureTheory Filter
noncomputable section
namespace Papers.SingleIndex

namespace Space
variable {T : Type} [Nonempty T]

theorem dominated (D F : Space T) (h : ∀ x y, D.d x y ≤ F.d x y) (hi : Integrable F.H) :
    Integrable D.H ∧ D.J ≤ F.J := by
  have hh (r : ℝ) : D.H r ≤ F.H r := by
    rw [H,H]
    split
    · next hr =>
        obtain ⟨s,hs,he⟩ := F.minimal hr
        have hc : Covers D.d r s := by
          intro x
          obtain ⟨y,hy,hd⟩ := hs x
          exact ⟨y,hy,(h x y).trans hd⟩
        exact sqrt_le_sqrt (log_le_log (by exact_mod_cast D.number_pos hr)
          (by exact_mod_cast (D.number_le hc).trans_eq he))
    exact le_rfl
  have h' := hi.mono' D.H_meas.aestronglyMeasurable (Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs,abs_of_nonneg (D.H_nonneg r)]
    exact hh r)
  exact ⟨h',integral_mono h' hi hh⟩

end Space

namespace Spline.Grid

variable {n : ℕ} (G : Grid n) {s a M A B : ℝ} (hn : 0 < n)
    (hs : 0 ≤ s) (ha : 0 ≤ a) {I : Type} [Nonempty I]
    (q : I → ℝ) (S : Finset I) [DecidableEq I]
    (pos : ∀ i, 0 < q i) (hm : 0 ≤ M) (window : ∀ i, q i*M ≤ G.z n)
    (cut : ∀ i ∉ S, a ≤ q i*M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {T : Type} [Fintype T] (u : T → Code n)

include hs ha pos hm window cut in
omit [Nonempty I] in
theorem eval_le (v w : Code n) (p : I × ℝ) :
    G.point q S hn s a M v w p ≤ G.large q S hn s a M v w :=
  le_ciSup (show BddAbove (range (G.point q S hn s a M v w)) from
    ⟨_, by rintro _ ⟨p,rfl⟩; exact G.point_le hn hs ha q S pos hm window cut v w p⟩) p

include hs ha pos hm window cut in
theorem large_tri (v w z : Code n) :
    G.large q S hn s a M v z ≤ G.large q S hn s a M v w + G.large q S hn s a M w z := by
  apply ciSup_le
  intro p
  refine le_trans ?_ (add_le_add (G.eval_le hn hs ha q S pos hm window cut v w p)
    (G.eval_le hn hs ha q S pos hm window cut w z p))
  unfold point
  split
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) (pos _).le
  simp

/-- The actual ρ₂ on the finite family of interpolated codes. -/
def metric (hs : 0 ≤ s) (ha : 0 ≤ a) (pos : ∀ i, 0 < q i) (hm : 0 ≤ M)
    (window : ∀ i, q i*M ≤ G.z n) (cut : ∀ i ∉ S, a ≤ q i*M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 < n) (u : T → Code n) : Space T where
  d x y := G.rho q S hn s a M A B (u x) (u y)
  self x := by simp [rho,large,point]
  symm x y := by
    have e : G.large q S hn s a M (u x) (u y) = G.large q S hn s a M (u y) (u x) := by
      unfold large
      congr 1
      funext p
      simp only [point,abs_sub_comm (G.value hn (u x) s a p.2)]
    unfold rho
    rw [e]
    split_ifs <;> first | rfl | (exfalso; solve_by_elim [Eq.symm])
  tri x y z := by
    unfold rho
    rw [add_add_add_comm (A * G.large _ _ _ _ _ _ (u x) (u y)),← mul_add,← mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_left (G.large_tri hn hs ha q S pos hm window cut _ _ _) hA)
    apply mul_le_mul_of_nonneg_left _ hB
    split_ifs <;> norm_num
    solve_by_elim [Eq.trans]
  nets _ hr := by
    refine ⟨Finset.univ,fun x => ⟨x,Finset.mem_univ _,?_⟩⟩
    simpa [rho,large,point] using hr.le

variable [Nonempty T] [DecidableEq T]

theorem code_entropy :
    let D := G.metric q S hs ha pos hm window cut hA hB hn u
    Integrable D.H ∧
      D.J ≤ 4*(A*(2*s*M)*(2*n))*(2*Link.metric.J) + 4*B*(Space.discrete T).J := by
  let D := G.metric q S hs ha pos hm window cut hA hB hn u
  let v (x : T) := embed hn (u x)
  obtain ⟨hi,hj⟩ := Link.metric.pull_bound v Link.integral_bound.1
  have hC : 0 ≤ A*(2*s*M)*(2*n) := by positivity
  obtain ⟨F,hf,hF,h⟩ := Space.mix_nonneg (Link.metric.pull v) (Space.discrete T) hC hB hi
    (Space.discrete_bound T).1
  have hle (x y : T) : D.d x y ≤ F.d x y := by
    rw [hf]
    refine (G.lemma25 hn hs ha q S pos hm window cut hA hB (u x) (u y)).trans ?_
    rw [lemma26 hn,← mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB)
    by_cases he : x = y
    · subst y; simp [Space.discrete]
    simp only [Space.discrete,if_neg he]
    split <;> norm_num
  obtain ⟨hd,hle'⟩ := D.dominated F hle hF
  exact ⟨hd,hle'.trans (h.trans (add_le_add (mul_le_mul_of_nonneg_left hj (by positivity)) le_rfl))⟩

/-- Number of segments on one side, with e = η/4. -/
def count (e μ : ℝ) := ⌈1/e⌉₊ + ⌈log (1/μ) / log (1+e)⌉₊

theorem count_le {e μ : ℝ} (he : 0 < e) (he' : e ≤ 1) (hμ : 0 < μ) (hμ' : μ ≤ 1/2) :
    e * count e μ ≤ 8 * log (1/μ) := by
  let t := log (1/μ)
  have ht : 1/2 < t := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2)
      ((le_div_iff₀ hμ).mpr (by linarith : 2*μ ≤ 1))
    unfold t
    linarith [log_two_gt_d9]
  have ht' : 0 < t := by linarith
  have hl : 0 < log (1+e) := log_pos (by linarith)
  have h₁ : e ≤ 2*log (1+e) := by
    have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (1+e)⁻¹)
    rw [log_inv] at h
    have h' : (1+e)⁻¹ ≤ 1-e/2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by positivity : (0:ℝ) < 1+e)]
      nlinarith
    linarith
  have h₂ : e * (t / log (1+e)) ≤ 2*t := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right h₁ ht'.le]
  have h₃ : e*(1/e) = 1 := by field_simp
  have h₄ := mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/e)) he
  have h₅ := mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ t/log (1+e))) he
  rw [count,Nat.cast_add]
  change e * ((⌈1/e⌉₊:ℝ) + ⌈t/log (1+e)⌉₊) ≤ 8*t
  linarith only [ht,h₂,h₃,h₄,h₅,he']

/-- Corollary 27. Applies to any finite code family, with the full
discrete entropy retained, before using the cardinality estimate. -/
theorem corollary27 {e μ L : ℝ} (he : 0 < e) (he' : e ≤ 1) (hμ : 0 < μ)
    (hμ' : μ ≤ 1/2) (hL : 0 ≤ L) (eq : n = count e μ) :
    let D := G.metric q S (mul_nonneg hL he.le) ha pos hm window cut hA hB hn u
    Integrable D.H ∧ D.J ≤
      256*A*L*M*log (1/μ)*Link.metric.J + 4*B*(Space.discrete T).J := by
  obtain ⟨hi,hj⟩ := G.code_entropy hn (mul_nonneg hL he.le) ha q S pos hm window cut hA hB u
  refine ⟨hi,hj.trans (add_le_add ?_ le_rfl)⟩
  have h : e*(n:ℝ) ≤ 8 * log (1/μ) := by rw [eq]; exact count_le he he' hμ hμ'
  have hj' := Link.metric.J_nonneg
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*A*L*M*Link.metric.J)]

end Spline.Grid
end Papers.SingleIndex
