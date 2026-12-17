import Papers.Core

open Finset
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}
abbrev Track (h w : ℕ) := Fin (w+1) → Fin h
abbrev Fleet (s h w : ℕ) := Fin s → Track h w

def gap (i j : Fin h) : ℝ := |(i.val:ℝ) - j.val|
def distSum (p : Track h w) (u : Fin w → ℝ) :=
  ∑ j, u j * gap (p j.castSucc) (p j.succ)
def bill (P : Fleet s h w) (u : Fin w → ℝ) := ∑ i, distSum (P i) u
def fare (P : Fleet s h w) := bill P (fun _ => 1)
def load (P : Fleet s h w) (t : Fin (w+1)) := univ.image fun i => P i t
def Covers (P Q : Fleet s h w) := ∀ t, load P t ⊆ load Q t
def Free (P : Fleet s h w) (t : Fin (w+1)) := Function.Injective fun i => P i t
def early (i : Fin w) : ℝ := w - (i.val:ℝ)

def delay (p : Track h w) (i : Fin w) : Track h w :=
  Function.update p i.succ (p i.castSucc)

/-- Moving an arrival back to its previous site saves its full incoming fare.
At most that amount is added to the single outgoing edge. -/
theorem delay_cost (p : Track h w) (i : Fin w) (u : Fin w → ℝ) (v : ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : 0 ≤ v)
    (drop : ∀ j : Fin w, j.castSucc = i.succ → u j ≤ v) :
    distSum (delay p i) u ≤ distSum p u -
      (u i - v)*gap (p i.castSucc) (p i.succ) := by
  let d := gap (p i.castSucc) (p i.succ)
  have hd : 0 ≤ d := abs_nonneg _
  let g (j : Fin w) := if j.castSucc = i.succ then v*d else 0
  have small : ∑ j, g j ≤ v*d := by
    by_cases h : ∃ j : Fin w, j.castSucc = i.succ
    · obtain ⟨j,hj⟩ := h
      rw [sum_eq_single j]
      · simp [g,hj]
      · intro k _ hk
        exact if_neg (fun e => hk (Fin.castSucc_injective w (e.trans hj.symm)))
      · simp
    · push_neg at h
      simpa [g,h] using mul_nonneg hv hd
  have cmp (j : Fin w) : u j * gap (delay p i j.castSucc) (delay p i j.succ) ≤
      u j * gap (p j.castSucc) (p j.succ) + g j - (if j = i then u i*d else 0) := by
    by_cases e : j = i
    · subst j
      have e : i.castSucc ≠ i.succ := by intro hh; simpa using congrArg Fin.val hh
      simp [delay,Function.update_of_ne e,g,e,d,gap]
    have ne := (Fin.succ_injective w).ne e
    rw [if_neg e,sub_zero,delay,Function.update_of_ne ne]
    by_cases f : j.castSucc = i.succ
    · rw [f,Function.update_self]; simp only [g,if_pos f]
      have tri : gap (p i.castSucc) (p j.succ) ≤ d + gap (p i.succ) (p j.succ) :=
        abs_sub_le _ _ _
      linarith only [mul_le_mul_of_nonneg_left tri (hu j),mul_le_mul_of_nonneg_right (drop j f) hd]
    · simp [Function.update_of_ne f,g,f]
  have b := sum_le_sum (s := univ) (fun j _ => cmp j)
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',if_pos (mem_univ i)] at b
  change distSum _ _ ≤ distSum _ _ + _ - _ at b
  change _ ≤ _ - _ * d
  linarith only [b,small]

theorem update_bill (Q : Fleet s h w) (i : Fin s) (p : Track h w) (u : Fin w → ℝ) :
    bill (Function.update Q i p) u = bill Q u - distSum (Q i) u + distSum p u := by
  unfold bill
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => distSum (Q j) u) (mem_univ i),
    Function.update_self]
  have e : ∑ j ∈ univ.erase i, distSum (Function.update Q i p j) u =
      ∑ j ∈ univ.erase i, distSum (Q j) u :=
    sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [e]; ring

theorem update_load (Q : Fleet s h w) {i j : Fin s} (ne : i ≠ j)
    (p : Track h w) (same : ∀ t, p t = Q i t ∨ Q i t = Q j t) :
    Covers Q (Function.update Q i p) := by
  intro t v hv
  obtain ⟨k,_,rfl⟩ := mem_image.mp hv
  apply mem_image.mpr
  by_cases e : k = i
  · subst k
    rcases same t with he|he
    · exact ⟨i,mem_univ _,by simp [he]⟩
    · exact ⟨j,mem_univ _,by rw [Function.update_of_ne ne.symm,he]⟩
  · exact ⟨k,mem_univ _,by rw [Function.update_of_ne e]⟩


def Eligible (P Q : Fleet s h w) :=
  Covers P Q ∧ fare Q ≤ fare P ∧ (Free P 0 → Free Q 0)

def Stable (Q : Fleet s h w) :=
  ∀ (i j : Fin s), i ≠ j → ∀ t : Fin w, Q i t.succ = Q j t.succ →
    Q i t.castSucc = Q i t.succ

theorem stable_min {P Q : Fleet s h w} (ok : Eligible P Q)
    (best : ∀ R, Eligible P R → bill Q early ≤ bill R early) : Stable Q := by
  intro i j ne t eq
  by_contra no
  let p := delay (Q i) t
  have sub : Covers Q (Function.update Q i p) := by
    apply update_load Q ne
    intro k
    by_cases e : k = t.succ
    · exact Or.inr (e.symm ▸ eq)
    exact Or.inl (by simp [p,delay,e])
  have eligible : Eligible P (Function.update Q i p) := by
    refine ⟨fun k => Subset.trans (ok.1 k) (sub k),?_,?_⟩
    · apply le_trans _ ok.2.1
      unfold fare
      rw [update_bill]
      have h := delay_cost (Q i) t (fun _ => 1) 1 (by simp) (by norm_num) (by simp)
      unfold p
      simp only [sub_self,zero_mul,sub_zero] at h
      linarith only [h]
    · have unchanged (k) : Function.update Q i p k 0 = Q k 0 := by
        by_cases e : k = i
        · subst k; simp [p,delay,Ne.symm (Fin.succ_ne_zero _)]
        simp [e]
      intro hv a b he
      dsimp only at he
      rw [unchanged,unchanged] at he
      exact ok.2.2 hv he
  have e := best _ eligible
  rw [update_bill] at e
  have low (k : Fin w) : 1 ≤ early k := by
    unfold early
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast k.isLt
  have drop (k : Fin w) (hk : k.castSucc = t.succ) : early k ≤ early t - 1 := by
    have g : k.val = t.val+1 := congrArg Fin.val hk
    unfold early
    rw [g,Nat.cast_add,Nat.cast_one]
    linarith
  have h := delay_cost (Q i) t early (early t-1) (fun k => by linarith [low k])
    (sub_nonneg.mpr (low t)) drop
  have pos : 0 < gap (Q i t.castSucc) (Q i t.succ) :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne no)))
  unfold p at e
  linarith only [h,e,pos]

theorem propagate {Q : Fleet s h w} (hQ : Stable Q) {i j : Fin s} (ne : i ≠ j)
    (t : Fin (w+1)) (eq : Q i t = Q j t) :
    ∀ k, k ≤ t → Q i k = Q i t ∧ Q i k = Q j k := by
  induction t using Fin.induction with
  | zero =>
    intro k le
    have : k = 0 := le_antisymm le (Fin.zero_le _)
    subst k; exact ⟨rfl,eq⟩
  | succ t ih =>
    intro k le
    rcases le.eq_or_lt with e|e
    · subst k; exact ⟨rfl,eq⟩
    have a := hQ i j ne t eq
    have b := hQ j i ne.symm t eq.symm
    obtain ⟨l,r⟩ := ih (a.trans (eq.trans b.symm)) k (show k.val ≤ t.val from Nat.le_of_lt_succ e)
    exact ⟨l.trans a,r⟩

theorem sweep (P : Fleet s h w) (cap : s ≤ h) :
    ∃ Q, Eligible P Q ∧ Stable Q ∧ Free Q (Fin.last w) := by
  classical
  let S := univ.filter (Eligible P)
  have hs : P ∈ S := mem_filter.mpr ⟨mem_univ _,fun _ => Subset.refl _,le_rfl,id⟩
  obtain ⟨D,hd,best⟩ := exists_min_image S (fun Q => bill Q early) ⟨P,hs⟩
  let T := S.filter fun Q => bill Q early = bill D early
  obtain ⟨Q,hq,maximal⟩ := exists_max_image T (fun R => (load R (Fin.last w)).card)
    ⟨D,mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨sq,eq⟩ := mem_filter.mp hq
  have ok := (mem_filter.mp sq).2
  have st := stable_min ok (fun R hR => eq.le.trans (best R (mem_filter.mpr ⟨mem_univ _,hR⟩)))
  refine ⟨Q,ok,st,?_⟩
  intro i j same
  by_contra ne
  have both (k) := propagate st ne (Fin.last w) same k (Fin.le_last _)
  have missing : ∃ a, a ∉ load Q (Fin.last w) := by
    by_contra! full
    let f := fun i => Q i (Fin.last w)
    have onto : Function.Surjective f := fun a => by
      obtain ⟨k,_,hk⟩ := mem_image.mp (full a)
      exact ⟨k,hk⟩
    have sz : h ≤ s := by simpa using Fintype.card_le_of_surjective f onto
    exact ne (((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨onto,by simp [le_antisymm cap sz]⟩).1 same)
  obtain ⟨a,ha⟩ := missing
  let R := Function.update Q i (fun _ => a)
  have sub : Covers Q R := update_load Q ne _ (fun k => Or.inr (both k).2)
  have bills (u : Fin w → ℝ) : bill R u = bill Q u := by
    have h : Q i = fun _ => Q i (Fin.last w) := funext fun k => (both k).1
    unfold R
    rw [update_bill,h]
    simp [distSum,gap]
  have hr : Eligible P R := by
    refine ⟨fun k => Subset.trans (ok.1 k) (sub k),?_,fun f => ?_⟩
    · unfold fare; rw [bills]; exact ok.2.1
    · exact False.elim (ne (ok.2.2 f (both 0).2))
  have ht : R ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,(bills _).trans eq⟩
  apply not_lt_of_ge (maximal _ ht)
  exact card_lt_card ⟨sub _,fun no => ha (no (mem_image.mpr ⟨i,mem_univ _,by simp [R]⟩))⟩

def rewind (P : Fleet s h w) : Fleet s h w := fun i t => P i t.rev

theorem rewind_fare (P : Fleet s h w) : fare (rewind P) = fare P := by
  unfold fare bill distSum
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Fin.revPerm)
  intro j
  change 1 * gap (P i j.castSucc.rev) (P i j.succ.rev) = 1 * gap (P i j.rev.castSucc) (P i j.rev.succ)
  rw [Fin.rev_succ,Fin.rev_castSucc,gap,gap,abs_sub_comm]

theorem unstack (P : Fleet s h w) (cap : s ≤ h) :
    ∃ Q, Covers P Q ∧ fare Q ≤ fare P ∧ ∀ t, Free Q t := by
  obtain ⟨R,ok,_,last⟩ := sweep (rewind P) cap
  obtain ⟨Q,hq,st,_⟩ := sweep (rewind R) cap
  have first : Free Q 0 := hq.2.2 (by simpa [Free,rewind] using last)
  refine ⟨Q,fun t => ?_,?_,fun t i j he => ?_⟩
  · apply Subset.trans _ (hq.1 t)
    simpa [load,rewind] using ok.1 t.rev
  · rw [← rewind_fare P]
    exact hq.2.1.trans ((rewind_fare R).le.trans ok.2.1)
  · by_contra ne
    exact ne (first (propagate st ne t he 0 (Fin.zero_le _)).2)
end
end Papers.ApproxModels.EMD
