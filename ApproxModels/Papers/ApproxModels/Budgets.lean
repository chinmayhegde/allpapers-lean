import Papers.ApproxModels.Greedy
import Papers.ApproxModels.Certificates

open Finset Real
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

/-- In addition to the table, charge a grid pass, selection of the start,
a pointer walk, and marking every visited position. -/
def roundCost (h w b : ℕ) := work h w b + (w+1)*h + h + 2*(w+1)

theorem round_bound (hh : 0 < h) {b B : ℕ} (hb : b ≤ B) :
    roundCost h w b ≤ 7*((w+1)*h)*(B+1)*h := by
  let n := (w+1)*h
  have hl : h ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have hw : w+1 ≤ n := Nat.le_mul_of_pos_right _ hh
  have b1 := Nat.mul_le_mul hl (Nat.succ_le_succ hb)
  have m : n*(B+1) ≤ n*(B+1)*h := Nat.le_mul_of_pos_right _ hh
  have r : n ≤ n*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
  have b2 : w*(h*(b+1)*(h+1)) ≤ 2*(n*(B+1)*h) := by
    calc
      _ ≤ (w+1)*(h*(B+1)*(2*h)) := Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (Nat.mul_le_mul_left h (Nat.succ_le_succ hb)) (by omega))
      _ = _ := by unfold n; ring
  change h*(b+1)+w*(h*(b+1)*(h+1))+n+h+2*(w+1) ≤ 7*n*(B+1)*h
  linarith only [b1,m,r,b2,hl,hw]

/-- Theorem 27 in table operations. The budget includes state zero. -/
theorem theorem27 [NeZero h] (μ : Grid h w → ℝ) (B s : ℕ) :
    (∀ i < s, Found μ (greedy μ B i) (quota B i) (chosen μ B i)) ∧
    ∑ i ∈ range s, roundCost h w (quota B i) ≤ 7*s*((w+1)*h)*(B+1)*h := by
  refine ⟨fun i _ => (Classical.choose_spec (exists_best μ _ _)).2,?_⟩
  have b (i) : quota B i ≤ B := by
    unfold quota
    have t : (B:ℝ)/(i+1:ℝ) ≤ B := div_le_self (by positivity) (by simp)
    simpa using Nat.floor_mono t
  apply le_trans (sum_le_sum (s := range s) (fun i _ =>
    round_bound (w := w) (NeZero.pos h) (b i)))
  simp only [sum_const,card_range,smul_eq_mul]
  exact le_of_eq (by ring)

theorem zero_budget (hh : 0 < h) (w : ℕ) :
    0 < roundCost h w 0 := by unfold roundCost work; positivity

/-- Equation (33) for positive total mass. No sign restriction on the logarithm. -/
theorem log_ratio {μ : Grid h w → ℝ} {m M δ : ℝ} (hh : 0 < h)
    (hm : 0 < m) (hu : ∀ i, μ i ≤ M) (ht : 0 < δ) (hx : 0 < ∑ i, μ i) :
    let n := ((w:ℝ)+1)*h
    log ((∑ i, μ i)/(m/limit w h*δ)) ≤ log (n^3/δ) + log (M/m) := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  have l : 0 < limit w h := by unfold limit; positivity
  have total : ∑ i, μ i ≤ n*M := by
    have t := sum_le_sum (s := univ) (fun i _ => hu i)
    simpa [Grid,n] using t
  have p := pos_of_mul_pos_right (hx.trans_le total) hn.le
  have a : limit w h ≤ n^2 := by
    have wh : (w:ℝ)+1 ≤ ((w:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) w]
    unfold limit n
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right wh (sq_nonneg _)
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  calc
    _ = (∑ i, μ i)*limit w h/(δ*m) := by field_simp; ring
    _ ≤ n*M*n^2/(δ*m) := div_le_div_of_nonneg_right
      (mul_le_mul total a l.le (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

/-- Initial exact check, midpoint tests and terminal query counted together. -/
theorem theorem36_calls {μ : Grid h w → ℝ} {m M δ B d : ℝ}
    (O : ℝ → Paths s h w) (hh : 0 < h) (hm : Valid μ m)
    (hu : ∀ i, μ i ≤ M) (ht : 0 < δ) (hb : 0 ≤ B) (hd : 1 < d) :
    let n := ((w:ℝ)+1)*h
    let X := ∑ i, μ i
    let ε := m/limit w h*δ
    let Q := O (m/(2*limit w h))
    let A := tailApprox μ O B d δ m
    ∃ k ≤ ⌈(log (n^3/δ) + log (M/m))/log 2⌉₊ + 2,
      (k = 1 ∧ A = Q) ∨ ∃ j, k = j+1 ∧ Queries O B d ε X 0 A j := by
  intro n X ε Q A
  by_cases hit : emd Q ≤ B ∧ tailMass μ Q = 0
  · exact ⟨1,by omega,Or.inl ⟨rfl,if_pos hit⟩⟩
  have eq : A = search O B d ε (fuel X ε) X 0 := if_neg hit
  have hp : 0 < ε := mul_pos (div_pos hm.1 (by unfold limit; positivity)) ht
  have hw : X-0 ≤ 2^fuel X ε*ε := by
    rw [sub_zero]
    by_cases pos : 0 < X
    · exact fuel_ok pos hp
    exact (le_of_not_gt pos).trans (by positivity)
  obtain ⟨j,hj,tr⟩ := search_cost O hb hd _ _ _ hw
  have b : fuel X ε ≤ ⌈(log (n^3/δ) + log (M/m))/log 2⌉₊ := by
    by_cases pos : 0 < X
    · exact Nat.ceil_mono (div_le_div_of_nonneg_right (log_ratio hh hm.1 hu ht pos)
        (log_nonneg (by norm_num)))
    have z := le_antisymm (le_of_not_gt pos) (sum_nonneg (s := univ) (fun i _ => positive hm i))
    simp [fuel,z]
  exact ⟨j+1,by omega,Or.inr ⟨j,rfl,eq.symm ▸ tr⟩⟩

end
end Papers.ApproxModels.EMD
