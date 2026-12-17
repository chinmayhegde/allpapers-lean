import Papers.ApproxModels.Prices

open Finset
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

variable {μ : Grid h w → ℝ} {m B d δ : ℝ} {Q R : Paths s h w} {O : ℝ → Paths s h w}

def Outcome (μ : Grid h w → ℝ) (B d δ : ℝ) (Q R : Paths s h w) :=
  (B ≤ emd Q ∧ emd Q ≤ d*B ∧ tailMass μ Q ≤ tailMass μ R) ∨
  (emd Q ≤ B ∧ tailMass μ Q ≤ (1+1/(d-1)+δ)*tailMass μ R)

def search (O : ℝ → Paths s h w) (B d ε : ℝ) : ℕ → ℝ → ℝ → Paths s h w
  | 0, l, _ => O l
  | n+1, l, r =>
    if l-r ≤ ε then O l else
    let p := (l+r)/2
    let Q := O p
    if B ≤ emd Q ∧ emd Q ≤ d*B then Q
    else if B < emd Q then search O B d ε n l p else search O B d ε n p r

theorem search_ok (hm : Valid μ m) (ho : Solver μ O) (hd : 1 < d)
    (ht : 0 < δ) (hr : emd R ≤ B) (he : m ≤ tailMass μ R)
    {ε : ℝ} (hp : 0 < ε) (heps : ε*limit w h ≤ m*δ)
    (n : ℕ) (l r : ℝ) (pos : 0 ≤ r) (le : r ≤ l) (width : l-r ≤ 2^n*ε)
    (left : emd (O l) ≤ B) (right : (d-1)*r*emd R ≤ tailMass μ R) :
    Outcome μ B d δ (search O B d ε n l r) R := by
  have finish (l r : ℝ) (pos : 0 ≤ r) (le : r ≤ l) (gap : l-r ≤ ε)
      (left : emd (O l) ≤ B) (right : (d-1)*r*emd R ≤ tailMass μ R) :
      Outcome μ B d δ (O l) R := by
    right
    refine ⟨left,?_⟩
    have u := pos.trans le
    have v : r*emd R ≤ tailMass μ R/(d-1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith only [right]
    have a := mul_le_mul_of_nonneg_right gap (emd_bounds R).1
    have b := mul_le_mul_of_nonneg_left (emd_bounds R).2 hp.le
    have c := compare ho u R
    have x : tailMass μ (O l) ≤ tailMass μ R + tailMass μ R/(d-1) + tailMass μ R*δ := by
      linarith only [a,b,c,v,heps,mul_le_mul_of_nonneg_right he ht.le,
        mul_nonneg u (emd_bounds (O l)).1]
    exact x.trans_eq (by ring)
  induction n generalizing l r with
  | zero => exact finish l r pos le (by simpa using width) left right
  | succ n ih =>
    rw [pow_succ] at width
    simp only [search]
    split
    next h => exact finish l r pos le h left right
    next =>
      let p := (l+r)/2
      have pp : 0 ≤ p := by unfold p; linarith
      have c := compare ho pp R
      split
      next h =>
        left
        change B ≤ emd (O p) ∧ emd (O p) ≤ d*B at h
        exact ⟨h.1,h.2,by
          change tailMass μ (O p) ≤ _
          linarith only [c,mul_le_mul_of_nonneg_left (hr.trans h.1) pp]⟩
      next h =>
        split
        next u =>
          have hv : d*B ≤ emd (O p) := le_of_not_ge fun e => h ⟨u.le,e⟩
          have a := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hr (show 0 ≤ d by linarith)).trans hv) pp
          have nn : 0 ≤ tailMass μ (O p) := sum_nonneg (fun i _ => positive hm i)
          exact ih l p pp (by unfold p;linarith) (by unfold p;linarith only [width])
            left (by linarith only [a,nn,c])
        next u =>
          exact ih p r pos (by unfold p;linarith) (by unfold p;linarith only [width]) (le_of_not_gt u) right

def fuel (X ε : ℝ) := ⌈Real.log (X/ε)/Real.log 2⌉₊

theorem fuel_ok {X ε : ℝ} (hx : 0 < X) (hp : 0 < ε) : X ≤ 2^fuel X ε * ε := by
  rw [← div_le_iff₀ hp,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    ← div_le_iff₀ (Real.log_pos (by norm_num))]
  exact Nat.le_ceil _

def tailApprox (μ : Grid h w → ℝ) (O : ℝ → Paths s h w) (B d δ m : ℝ) :=
  let Q := O (m/(2*limit w h))
  let ε := m/limit w h*δ
  let X := ∑ i, μ i
  if emd Q ≤ B ∧ tailMass μ Q = 0 then Q else search O B d ε (fuel X ε) X 0

theorem theorem34 (hm : Valid μ m) (ho : Solver μ O) (hh : 0 < h) (hb : 0 ≤ B)
    (hd : 1 < d) (ht : 0 < δ) (hr : emd R ≤ B) :
    Outcome μ B d δ (tailApprox μ O B d δ m) R := by
  have hl : 0 < limit w h := by unfold limit; positivity
  have hE : 0 ≤ tailMass μ R := sum_nonneg (fun i _ => positive hm i)
  have hdp : 0 < d-1 := by linarith
  simp only [tailApprox]
  split
  next h => exact Or.inr ⟨h.1,by rw [h.2]; positivity⟩
  next hn =>
    have he : m ≤ tailMass μ R := by
      apply (tail_gap hm R).resolve_left
      intro e
      have r := lemma33 ho hm hh hr e
      exact hn ⟨r.2,r.1⟩
    have ht' : 0 < ∑ i, μ i := (hm.1.trans_le he).trans_le
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => positive hm i))
    have hp : 0 < m/limit w h*δ := mul_pos (div_pos hm.1 hl) ht
    have ep : m/limit w h*δ*limit w h ≤ m*δ := by rw [mul_right_comm,div_mul_cancel₀ _ hl.ne']
    refine search_ok hm ho hd ht hr he hp ep _ _ _ le_rfl ht'.le ?_ ((initial ho hm ht').trans_le hb) ?_
    · rw [sub_zero]; exact fuel_ok ht' hp
    · simpa using hE

theorem corollary35 {c p : ℝ} (hm : Valid μ m) (ho : Solver μ O) (hh : 0 < h)
    (hb : 0 ≤ B) (ht : 0 < δ) (hu : δ < c-1) (hp : 1 ≤ p) (hr : emd R ≤ B) :
    let d := 1+1/(c-δ-1)
    let U := tailApprox μ O B d δ m
    emd U ≤ d*B ∧ (tailMass μ U)^(p⁻¹) ≤ c^(p⁻¹)*(tailMass μ R)^(p⁻¹) := by
  intro d U
  have hc : 1 < c := by linarith
  have hd : 1 < d := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hE : 0 ≤ tailMass μ R := sum_nonneg (fun i _ => positive hm i)
  have eq : 1+1/(d-1)+δ = c := by unfold d; rw [add_sub_cancel_left,one_div_one_div]; ring
  have b : emd U ≤ d*B ∧ tailMass μ U ≤ c*tailMass μ R := by
    rcases theorem34 hm ho hh hb hd ht hr with h|h
    · exact ⟨h.2.1,h.2.2.trans (le_mul_of_one_le_left hE hc.le)⟩
    · rw [← eq]
      exact ⟨h.1.trans (le_mul_of_one_le_left hb hd.le),h.2⟩
  rw [← Real.mul_rpow (by linarith : 0 ≤ c) hE]
  exact ⟨b.1,Real.rpow_le_rpow (sum_nonneg (fun i _ => positive hm i)) b.2
    (inv_nonneg.mpr (by linarith))⟩

end
end Papers.ApproxModels.EMD
