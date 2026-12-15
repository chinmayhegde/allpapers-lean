import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Standalone audit. The first section models a unit path by index intervals.
The second section is conditional on the PCSF cost/prize and pruning bounds. -/
namespace Papers.Graph.Audit

section Path
variable {n : ℕ}
-- Coordinates 0,...,n followed by one last coordinate n+1.
abbrev Signal (n : ℕ) := (Fin (n+1) → ℝ) × ℝ

def window (k : ℕ) (x : Signal n) : Prop :=
  ∃ l : ℕ, l + k ≤ n+2 ∧
    (∀ i, x.1 i ≠ 0 → l ≤ i.val ∧ i.val < l+k) ∧
    (x.2 ≠ 0 → l ≤ n+1 ∧ n+1 < l+k)

def X (x : Signal n) (i : Fin (n+1)) : ℝ :=
  if i = 0 then x.1 i + x.2 else x.1 i

theorem linear (x y : Signal n) (r : ℝ) : X (r • x + y) = r • X x + X y := by
  funext i
  by_cases h : i = 0 <;> simp [X,h]; ring

theorem isometry {k : ℕ} (short : k ≤ n+1) (x : Signal n) (hx : window k x) :
    (∑ i, X x i ^ 2) = (∑ i, x.1 i ^ 2) + x.2 ^ 2 := by
  obtain ⟨l,_,h,h'⟩ := hx
  have disj : x.1 0 = 0 ∨ x.2 = 0 := by
    by_cases h0 : x.1 0 = 0
    · exact .inl h0
    right
    by_contra hn
    have h1 := (h 0 h0).1
    have h2 := (h' hn).2
    simp at h1
    omega
  have eq (i : Fin (n+1)) : X x i ^ 2 = x.1 i ^ 2 + if i = 0 then x.2 ^ 2 else 0 := by
    by_cases hi : i = 0
    · subst i
      rcases disj with h0|h0 <;> simp [X,h0]
    simp [X,hi]
  simp [eq,Finset.sum_add_distrib]

def left (n : ℕ) : Signal n := (fun i => if i = 0 then 1 else 0,0)
def right (n : ℕ) : Signal n := (fun _ => 0,1)

theorem collision {s : ℕ} (hs : 1 ≤ s) (fits : s ≤ n+2) :
    window s (left n) ∧ window s (right n) ∧ left n ≠ right n ∧ X (left n) = X (right n) := by
  refine ⟨⟨0,by omega,?_,by simp [left]⟩,⟨n+2-s,by omega,by simp [right],?_⟩,?_,?_⟩
  · intro i h
    by_cases hi : i = 0
    · subst i; simp; omega
    simp [left,hi] at h
  · intro _; omega
  · intro h
    have bad := congrArg Prod.snd h
    simp [left,right] at bad
  · funext i
    by_cases hi : i = 0 <;> simp [X,left,right,hi]

theorem impossible {s : ℕ} (hs : 1 ≤ s) (fits : s ≤ n+2) :
    ¬ ∃ D : (Fin (n+1) → ℝ) → Signal n, ∀ x, window s x → D (X x) = x := by
  rintro ⟨D,h⟩
  obtain ⟨a,b,ne,eq⟩ := collision hs fits
  exact ne ((h _ a).symm.trans ((congrArg D eq).trans (h _ b)))
end Path

section Head
/- All costs are divided by C, all prizes by OPT, and multipliers are
rescaled by OPT/C. The strengthened extraction applies to a forest with cost
above one only. For cost at most one, use the forest itself. -/

theorem light {l x L out : ℝ} (hl : 14/13 ≤ l) (hx : 0 ≤ x) (cap : x ≤ 2)
    (gw : 2*l*(L-1) ≥ x-2)
    (keep : x ≤ 1 → L ≤ out)
    (prune : 1 < x → L ≤ 6*x*out) : 1/14 ≤ out := by
  have lower : 1/14 + 13*x/28 ≤ L := by
    by_cases h : 1 ≤ L
    · linarith
    linarith only [gw,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (le_of_not_ge h))]
  rcases le_or_gt x 1 with h|h
  · linarith [keep h]
  have half : x/2 ≤ L := by linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  linarith [prune h]

theorem heavy {r y R out : ℝ} (hr : 0 ≤ r) (small : r ≤ 7/6) (hy : 2 < y)
    (gw : 2*r*(R-1) ≥ y-2) (prune : R ≤ 6*y*out) : 1/14 ≤ out := by
  have hR : 1 ≤ R := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr bad.le)]
  have density : 3*y ≤ 7*R := by
    linarith only [gw,mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hR)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < y)
  linarith

/-- Return the more valuable of the left and right candidates after
enforcing cost ≤ C on both. Assumes Eq. (17), Lemma 16 and the bracket.
The early exit is covered by light since l ≥ 2 when OPT ≥ πmin. -/
theorem repairedHead {l r x y L R a b : ℝ}
    (width : r-l ≤ 1/338) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (cap : x ≤ 2) (hy : 2 < y)
    (gl : 2*l*(L-1) ≥ x-2) (gr : 2*r*(R-1) ≥ y-2)
    (keep : x ≤ 1 → L ≤ a) (pl : 1 < x → L ≤ 6*x*a)
    (pr : R ≤ 6*y*b) : 1/14 ≤ max a b := by
  rcases le_or_gt (14/13:ℝ) l with hl|hl
  · exact (light hl hx cap gl keep pl).trans (le_max_left _ _)
  · exact (heavy hr (by linarith) hy gr pr).trans (le_max_right _ _)
end Head

end Papers.Graph.Audit
