import Papers.ApproxModels.Transport

open Finset
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

def limit (w h : ℕ) : ℝ := (w+1:ℝ)*h^2

theorem emd_bounds (Q : Paths s h w) : 0 ≤ emd Q ∧ emd Q ≤ limit w h := by
  have sh : (s:ℝ) ≤ h := by
    have e := Fintype.card_le_of_injective _ (Q 0).injective
    simp only [Fintype.card_fin] at e
    exact_mod_cast e
  unfold emd cost travel
  constructor
  · positivity
  calc
    _ ≤ ∑ _ : Fin w, ∑ _ : Fin s, (h:ℝ) := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      have a : (((Q j.castSucc i).val):ℝ) < h := by exact_mod_cast (Q j.castSucc i).isLt
      have b : (((Q j.succ i).val):ℝ) < h := by exact_mod_cast (Q j.succ i).isLt
      simp only [Equiv.Perm.one_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Q j.succ i).val],
        by linarith [Nat.cast_nonneg (α := ℝ) (Q j.castSucc i).val]⟩
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,limit]
      nlinarith [mul_le_mul_of_nonneg_left sh (show 0 ≤ (w:ℝ)*h by positivity)]

theorem integer_gap (Q : Paths s h w) (hp : 0 < emd Q) : 1 ≤ emd Q := by
  have aux {α : Type} [Fintype α] (f : α → ℝ) (hn : ∀ i, 0 ≤ f i)
      (h : ∀ i, 0 < f i → 1 ≤ f i) (e : 0 < ∑ i, f i) : 1 ≤ ∑ i, f i := by
    by_contra! hlt
    have hnz : ∀ i, f i ≤ 0 := fun i => le_of_not_gt fun hi =>
      (not_le.mpr hlt) ((h i hi).trans (single_le_sum (fun j _ => hn j) (mem_univ i)))
    exact (not_le.mpr e) (sum_nonpos (fun i _ => hnz i))
  unfold emd cost travel at *
  refine aux _ (fun j => by positivity) (fun j hj => aux _ (fun i => abs_nonneg _)
    (fun i hi => ?_) hj) hp
  simp only [Equiv.Perm.one_apply] at *
  generalize (Q j.castSucc i).val = a, (Q j.succ i).val = b at *
  rcases lt_trichotomy a b with e|e|e
  · rw [abs_sub_comm]
    exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast e : (a:ℝ)+1 ≤ b)) (le_abs_self _)
  · simp [e] at hi
  · exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast e : (b:ℝ)+1 ≤ a)) (le_abs_self _)

variable {μ : Grid h w → ℝ} {m B d δ : ℝ} {Q R : Paths s h w}

def Valid (μ : Grid h w → ℝ) (m : ℝ) :=
  0 < m ∧ ∀ i, μ i = 0 ∨ m ≤ μ i

theorem positive (hm : Valid μ m) (i) : 0 ≤ μ i :=
  (hm.2 i).elim (fun e => e.ge) (fun e => hm.1.le.trans e)

theorem tail_gap (hm : Valid μ m) (Q : Paths s h w) :
    tailMass μ Q = 0 ∨ m ≤ tailMass μ Q := by
  by_cases a : ∀ i ∈ (sites Q)ᶜ, μ i = 0
  · exact Or.inl (sum_eq_zero a)
  push_neg at a
  obtain ⟨i,hi,hn⟩ := a
  exact Or.inr (((hm.2 i).resolve_left hn).trans (single_le_sum (fun j _ => positive hm j) hi))

def Solver (μ : Grid h w → ℝ) (O : ℝ → Paths s h w) :=
  ∀ p, 0 ≤ p → ∃ π, Optimal μ p (O p) π

theorem exists_solver (Q : Paths s h w) (μ : Grid h w → ℝ) :
    ∃ O : ℝ → Paths s h w, Solver μ O := by
  classical
  letI : Finite (Column s h) := Finite.of_injective
    (fun a : Column s h => (a : Fin s → Fin h)) (by intro a b e; ext i; exact congrArg Fin.val (congrFun e i))
  letI := Fintype.ofFinite (Paths s h w)
  letI : Nonempty (Paths s h w) := ⟨Q⟩
  have ex (p : ℝ) := exists_min_image univ (fun U : Paths s h w => flowCost μ p U (fun _ => 1))
    univ_nonempty
  choose O _ best using ex
  exact ⟨O,fun p hp => ⟨fun _ => 1,fun R π => (best p R (mem_univ _)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (emd_min R π) hp))⟩⟩

variable {O : ℝ → Paths s h w}

theorem compare (ho : Solver μ O) {p : ℝ} (hp : 0 ≤ p) (R : Paths s h w) :
    tailMass μ (O p)+p*emd (O p) ≤ tailMass μ R+p*emd R := by
  obtain ⟨π,h⟩ := ho p hp
  exact uncross hp h R

theorem lemma33 (ho : Solver μ O) (hm : Valid μ m) (hh : 0 < h)
    (hr : emd R ≤ B) (he : tailMass μ R = 0) :
    let p := m/(2*limit w h)
    tailMass μ (O p) = 0 ∧ emd (O p) ≤ B := by
  intro p
  have hL : 0 < limit w h := by unfold limit; positivity
  have mp := hm.1
  have hp : 0 < p := by unfold p; positivity
  have e : p*limit w h = m/2 := by unfold p; field_simp;ring
  have g := compare ho hp.le R
  have b := mul_le_mul_of_nonneg_left (emd_bounds R).2 hp.le
  have z := mul_nonneg hp.le (emd_bounds (O p)).1
  have t : tailMass μ (O p) = 0 := (tail_gap hm _).resolve_right (by linarith)
  exact ⟨t,(le_of_mul_le_mul_left (by linarith only [he,g,t] : p*emd (O p) ≤ p*emd R) hp).trans hr⟩

theorem flat (q : Column s h) : emd (w := w) (fun _ => q) = 0 := by
  simp [emd,cost,travel]

theorem initial (ho : Solver μ O) (hm : Valid μ m) (ht : 0 < ∑ i, μ i) :
    emd (O (∑ i, μ i)) = 0 := by
  let p := ∑ i, μ i
  let U := O p
  by_contra hn
  have hp : 0 < p := ht
  have u : p ≤ p*emd U := le_mul_of_one_le_right hp.le
    (integer_gap U (lt_of_le_of_ne (emd_bounds U).1 (Ne.symm hn)))
  have t : 0 ≤ tailMass μ U := sum_nonneg (fun i _ => positive hm i)
  have bad (q : Column s h) : tailMass μ U = 0 ∧ (∑ i ∈ sites (w := w) (fun _ => q), μ i) = 0 := by
    have b := compare ho hp.le (fun _ => q)
    rw [flat,mul_zero,add_zero] at b
    let C : Paths s h w := fun _ => q
    have e : (∑ i ∈ sites C, μ i) + tailMass μ C = p := sum_add_sum_compl _ _
    have l : 0 ≤ ∑ i ∈ sites C, μ i := sum_nonneg (fun i _ => positive hm i)
    change tailMass μ U + p*emd U ≤ tailMass μ C at b
    change _ ∧ (∑ i ∈ sites C, μ i) = 0
    constructor <;> linarith only [b,l,t,u,e]
  have z : ∑ i ∈ sites U, μ i = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨⟨j,l⟩,_,rfl⟩ := mem_image.mp hi
    have hmem : (j,U j l) ∈ sites (w := w) (fun _ => U j) :=
      mem_image.mpr ⟨(j,l),mem_univ _,rfl⟩
    exact le_antisymm ((single_le_sum (fun k _ => positive hm k) hmem).trans_eq (bad (U j)).2)
      (positive hm _)
  have eq : (∑ i ∈ sites U, μ i) + tailMass μ U = p := sum_add_sum_compl _ _
  linarith only [eq,z,(bad (U 0)).1,hp]

end
end Papers.ApproxModels.EMD
