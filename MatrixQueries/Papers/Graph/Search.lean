import Papers.Graph.Audit
import Papers.Core
namespace Papers.Graph
noncomputable section

/-- Search an arbitrary predicate. No monotonicity or continuity is required.
Cache the two endpoint certificates. Exactly one new evaluation per level. -/
def halve (test : ℝ → Bool) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, a,b => (a,b)
  | n+1,a,b =>
    let m := (a+b)/2
    if test m then halve test n m b else halve test n a m

theorem bisection (test : ℝ → Bool) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (left : test a = true) (right : test b = false) :
    let z := halve test n a b
    0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ test z.1 = true ∧ test z.2 = false ∧
      (z.2-z.1)*2^n = b-a := by
  induction n generalizing a b with
  | zero => simp [halve,ha,hab,left,right]
  | succ n ih =>
    rw [halve]
    split
    next h =>
      obtain ⟨l,p,q,r,w⟩ := ih _ _ (by linarith) (by linarith) h right
      exact ⟨l,p,q,r,by rw [pow_succ]; linarith only [w]⟩
    next h =>
      obtain ⟨l,p,q,r,w⟩ := ih _ _ ha (by linarith) left (Bool.eq_false_iff.mpr h)
      exact ⟨l,p,q,r,by rw [pow_succ]; linarith only [w]⟩

variable {α : Type}
structure Instance (α : Type) where
  cost : α → ℝ
  prize : α → ℝ
  total : ℝ
  gap : ℝ
  positive : 0 < gap
  range : gap ≤ total
  nonneg : ∀ f, 0 ≤ cost f
  lower : ∀ f, 0 ≤ prize f
  upper : ∀ f, prize f ≤ total
  discrete : ∀ f, prize f = 0 ∨ gap ≤ prize f
  remainder : ∀ f, total - prize f = 0 ∨ gap ≤ total - prize f
  free : ∃ f, cost f = 0

def GW (I : Instance α) (gw : ℝ → ℝ → α) : Prop :=
  ∀ a b, 0 ≤ a → 0 ≤ b → ∀ f,
    a*I.cost (gw a b) + 2*b*(I.total-I.prize (gw a b)) ≤
    2*a*I.cost f + 2*b*(I.total-I.prize f)

def Pruner (I : Instance α) (trim : α → α) : Prop :=
  ∀ f, I.cost (trim f) ≤ 1 ∧
    (I.cost f ≤ 1 → I.prize f ≤ I.prize (trim f)) ∧
    (1 < I.cost f → I.prize f ≤ 6*I.cost f*I.prize (trim f))

def prefer (I : Instance α) (f g : α) : α := if I.prize f < I.prize g then g else f

def headSearch (I : Instance α) (gw : ℝ → ℝ → α) (trim : α → α) (n : ℕ) : α :=
  let b := 2/I.gap
  let test := fun l => decide (I.cost (gw 1 l) ≤ 2)
  if test b then trim (gw 1 b)
  else
    let z := halve test n 0 b
    prefer I (trim (gw 1 z.1)) (trim (gw 1 z.2))

variable {I : Instance α} {gw : ℝ → ℝ → α} {trim : α → α}

theorem gwHead (ok : GW I gw) (l : ℝ) (hl : 0 ≤ l) (f : α) (hf : I.cost f ≤ 1) :
    I.cost (gw 1 l)-2 ≤ 2*l*(I.prize (gw 1 l)-I.prize f) := by
  linarith only [ok 1 l (by norm_num) hl f,hf]

/-- Normalized costs, arbitrary prize units. -/
theorem leftHead (ok : GW I gw) (pr : Pruner I trim) (l : ℝ) (hl : 0 ≤ l)
    (cap : I.cost (gw 1 l) ≤ 2) (f : α) (hf : I.cost f ≤ 1)
    (big : 14/13 ≤ l * I.prize f) : I.prize f ≤ 14*I.prize (trim (gw 1 l)) := by
  let g := gw 1 l
  have hp : 0 < I.prize f := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos hl bad]
  have e := gwHead ok l hl f hf
  have h := Audit.light (x := I.cost g) (L := I.prize g / I.prize f)
    (out := I.prize (trim g)/I.prize f) big (I.nonneg g) cap
    (by rw [div_sub_one hp.ne',← mul_div_assoc,ge_iff_le,le_div_iff₀ hp]; dsimp [g]; linarith only [mul_le_mul_of_nonneg_right e hp.le])
    (fun h => div_le_div_of_nonneg_right ((pr g).2.1 h) hp.le)
    (fun h => by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ((pr g).2.2 h) hp.le)
  linarith only [(le_div_iff₀ hp).mp h]

theorem head_search_correct (ok : GW I gw) (pr : Pruner I trim) (n : ℕ)
    (precision : 676*I.total ≤ 2^n * I.gap) :
    let out := headSearch I gw trim n
    I.cost out ≤ 1 ∧ ∀ f, I.cost f ≤ 1 → I.prize f ≤ 14*I.prize out := by
  let b := 2/I.gap
  let test := fun l => decide (I.cost (gw 1 l) ≤ 2)
  have gp := I.positive
  have bp : 0 ≤ b := by unfold b; positivity
  unfold headSearch
  dsimp only
  split
  next hb =>
    refine ⟨(pr _).1,fun f hf => ?_⟩
    rcases I.discrete f with h|h
    · linarith only [h,I.lower (trim (gw 1 (2/I.gap)))]
    apply leftHead ok pr b bp (of_decide_eq_true hb) f hf
    rw [show b = 2/I.gap from rfl,div_mul_eq_mul_div,le_div_iff₀ gp]
    linarith
  next hb =>
    obtain ⟨free,hfree⟩ := I.free
    have base : test 0 = true := decide_eq_true (by
      linarith only [ok 1 0 (by norm_num) le_rfl free,hfree])
    let z := halve test n 0 b
    obtain ⟨hl,hle,tl,tr,width⟩ := bisection test n 0 b le_rfl bp base (Bool.eq_false_iff.mpr hb)
    have cap : I.cost (gw 1 z.1) ≤ 2 := of_decide_eq_true tl
    have over : 2 < I.cost (gw 1 z.2) := lt_of_not_ge (of_decide_eq_false tr)
    let L := trim (gw 1 z.1)
    let R := trim (gw 1 z.2)
    change I.cost (prefer I L R) ≤ 1 ∧ _
    constructor
    · unfold prefer; split <;> exact (pr _).1
    intro f hf
    have best : I.prize (prefer I L R) = max (I.prize L) (I.prize R) := by
      unfold prefer; split
      next h => exact (max_eq_right h.le).symm
      next h => exact (max_eq_left (le_of_not_gt h)).symm
    change I.prize f ≤ 14*I.prize (prefer I L R)
    rw [best]
    rcases le_or_gt (14/13:ℝ) (z.1*I.prize f) with big|small
    · exact (leftHead ok pr z.1 hl cap f hf big).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have hr : 0 ≤ z.2 := hl.trans hle
    have narrow : (z.2-z.1)*I.total ≤ 1/338 := by
      apply le_of_mul_le_mul_right _ (show 0 < 2^n * I.gap by positivity)
      have ww : (z.2-z.1)*2^n*I.gap = 2 := by
        rw [width,sub_zero,show b = 2/I.gap from rfl,div_mul_cancel₀ _ gp.ne']
      linarith only [precision,congrArg (fun x => x*I.total) ww]
    have ub : z.2*I.prize f ≤ 7/6 := by
      linarith only [small,narrow,mul_le_mul_of_nonneg_left (I.upper f) (sub_nonneg.mpr hle)]
    rcases (I.lower f).eq_or_lt with h|hp
    · linarith only [h,I.lower R,le_max_right (I.prize L) (I.prize R)]
    let g := gw 1 z.2
    have e := gwHead ok z.2 hr f hf
    have h := Audit.heavy (R := I.prize g/I.prize f) (out := I.prize R/I.prize f)
      (mul_nonneg hr hp.le) ub over
      (by rw [div_sub_one hp.ne',← mul_div_assoc,ge_iff_le,le_div_iff₀ hp]; dsimp [g]; linarith only [mul_le_mul_of_nonneg_right e hp.le])
      (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ((pr g).2.2 (lt_trans (by norm_num) over)) hp.le)
    linarith only [(le_div_iff₀ hp).mp h,le_max_right (I.prize L) (I.prize R)]

def tailSearch (I : Instance α) (gw : ℝ → ℝ → α) (n : ℕ) : α :=
  let a := I.gap/2
  let b := 4*I.total
  let test := fun l => decide (5/2 < I.cost (gw l 1))
  if test a then gw (halve test n a b).2 1 else gw a 1

theorem lemma14 (ok : GW I gw) (f : α) (hf : I.cost f ≤ 1)
    (zero : I.total - I.prize f = 0) :
    I.cost (gw (I.gap/2) 1) ≤ 2 ∧ I.total - I.prize (gw (I.gap/2) 1) = 0 := by
  have gp := I.positive
  let g := gw (I.gap/2) 1
  have h := ok (I.gap/2) 1 (by positivity) (by norm_num) f
  have h0 : I.total - I.prize g = 0 := by
    rcases I.remainder g with h0|bad
    · exact h0
    dsimp [g] at *
    linarith only [bad,h,zero,mul_le_mul_of_nonneg_left hf gp.le,
      mul_nonneg gp.le (I.nonneg (gw (I.gap/2) 1)),gp]
  refine ⟨?_,h0⟩
  dsimp [g] at h0
  apply le_of_mul_le_mul_left _ gp
  linarith only [h,zero,h0,mul_le_mul_of_nonneg_left hf gp.le]

theorem tail_search_correct (ok : GW I gw) (n : ℕ) (precision : 676*I.total ≤ 2^n * I.gap) :
    let out := tailSearch I gw n
    I.cost out ≤ 5/2 ∧ ∀ f, I.cost f ≤ 1 →
      I.total-I.prize out ≤ 5.4*(I.total-I.prize f) := by
  let a := I.gap/2
  let b := 4*I.total
  let test := fun l => decide (5/2 < I.cost (gw l 1))
  have gp := I.positive
  have tp := gp.trans_le I.range
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have ab : a ≤ b := by dsimp [a,b]; linarith [I.range]
  change I.cost (if test a then gw (halve test n a b).2 1 else gw a 1) ≤ _ ∧ _
  by_cases h : test a = true
  · obtain ⟨free,hfree⟩ := I.free
    have high : test b = false := by
      apply decide_eq_false
      intro bad
      have bound := ok b 1 bp.le (by norm_num) free
      rw [hfree] at bound
      have eq : b = 4*I.total := rfl
      linarith only [bound,I.upper (gw b 1),I.lower free,eq,
        mul_lt_mul_of_pos_left bad bp,tp]
    let z := halve test n a b
    obtain ⟨hl,hle,tl,tr,width⟩ := bisection test n a b ap ab h high
    have low : 5/2 < I.cost (gw z.1 1) := of_decide_eq_true tl
    have cap : I.cost (gw z.2 1) ≤ 5/2 := le_of_not_gt (of_decide_eq_false tr)
    simp only [tailSearch,show decide (5/2 < I.cost (gw (I.gap/2) 1)) = true from h,
      h,if_true]
    refine ⟨cap,fun f hf => ?_⟩
    have gap : I.gap ≤ I.total-I.prize f := by
      rcases I.remainder f with hz|hh
      · have bad : 5/2 < I.cost (gw (I.gap/2) 1) := of_decide_eq_true h
        linarith [(lemma14 ok f hf hz).1]
      exact hh
    have small : z.1 ≤ 4*(I.total-I.prize f) := by
      linarith only [ok z.1 1 hl (by norm_num) f,I.upper (gw z.1 1),
        mul_le_mul_of_nonneg_left low.le hl,mul_le_mul_of_nonneg_left hf hl]
    have near : z.2-z.1 ≤ 0.4*I.gap := by
      apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^n by positivity)
      change (z.2-z.1)*2^n = b-a at width
      linarith only [width,precision,tp,ap,show b = 4*I.total from rfl]
    have hr : 0 ≤ z.2 := hl.trans hle
    change I.total-I.prize (gw z.2 1) ≤ _
    linarith only [gap,small,near,ok z.2 1 hr (by norm_num) f,
      mul_nonneg hr (I.nonneg (gw z.2 1)),mul_le_mul_of_nonneg_left hf hr]
  · have cap : I.cost (gw a 1) ≤ 5/2 := le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h))
    simp only [tailSearch,show ¬decide (5/2 < I.cost (gw (I.gap/2) 1)) = true from h,h,if_false]
    refine ⟨cap,fun f hf => ?_⟩
    rcases I.remainder f with hz|gap
    · change I.total-I.prize (gw (I.gap/2) 1) ≤ _
      rw [(lemma14 ok f hf hz).2,hz]; norm_num
    change I.total-I.prize (gw a 1) ≤ _
    linarith only [gap,gp,show a = I.gap/2 from rfl,ok a 1 ap (by norm_num) f,
      mul_nonneg ap (I.nonneg (gw a 1)),mul_le_mul_of_nonneg_left hf ap]
end
end Papers.Graph
