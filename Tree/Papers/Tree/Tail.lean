import Papers.Tree.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Papers.Tree
open Forest Finset

def total : Forest → ℝ
  | empty => 0
  | node w c s => w + total c + total s

def Nonneg : Forest → Prop
  | empty => True
  | node w c s => 0 ≤ w ∧ Nonneg c ∧ Nonneg s

theorem total_nonneg {f : Forest} (h : Nonneg f) : 0 ≤ total f := by
  induction f with
  | empty => exact le_rfl
  | node w c s i j => exact add_nonneg (add_nonneg h.1 (i h.2.1)) (j h.2.2)

theorem captured {f : Forest} {a : ℝ} {n : ℕ} (h : Nonneg f) (m : Feasible f a n) :
    a ≤ total f := by
  induction m with
  | nil => exact le_rfl
  | skip _ ih =>
    exact le_add_of_nonneg_of_le (add_nonneg h.1 (total_nonneg h.2.1)) (ih h.2.2)
  | take _ _ i j => exact add_le_add (add_le_add le_rfl (i h.2.1)) (j h.2.2)

theorem high_empty (f : Forest) (l : ℝ) (high : ∀ t ∈ breaks f, t ≤ l) :
    pick l f = (0,0) := by
  induction f with
  | empty => rfl
  | node w c s _ ih =>
    simp only [breaks,mem_insert,mem_union] at high
    rw [pick,if_neg (mt (active w c l).mp (not_lt.mpr (high _ (.inl rfl))))]
    exact ih fun t ht => high t (.inr (.inr ht))

/-- A finite Pareto scan. Extra child thresholds are harmless. -/
def grid (f : Forest) := insert (0:ℝ) (breaks f)

theorem endpoint (f : Forest) {l : ℝ} (hl : 0 ≤ l) :
    ∃ t ∈ grid f, 0 ≤ t ∧ t ≤ l ∧ pick t f = pick l f := by
  let P := (grid f).filter fun t => t ≤ l
  have hz : 0 ∈ P := mem_filter.mpr ⟨mem_insert_self _ _,hl⟩
  obtain ⟨t,ht,b⟩ := P.exists_max_image id ⟨0,hz⟩
  obtain ⟨tg,tl⟩ := mem_filter.mp ht
  refine ⟨t,tg,b _ hz,tl,constant_on f tl ?_⟩
  intro u hu tu
  exact lt_of_not_ge fun ul => not_le_of_gt tu (b u (mem_filter.mpr
    ⟨mem_insert_of_mem hu,ul⟩))

def Fits (f : Forest) (B l : ℝ) := 0 ≤ l ∧ (count f l : ℝ) ≤ B

theorem scan (f : Forest) {B : ℝ} (hb : 1 ≤ B) :
    ∃ l ∈ grid f, Fits f B l ∧ ∀ t, Fits f B t → l ≤ t := by
  classical
  let D := (grid f).filter (Fits f B)
  obtain ⟨u,hu,top⟩ := (grid f).exists_max_image id ⟨0,mem_insert_self _ _⟩
  have e := high_empty f u (fun t ht => top t (mem_insert_of_mem ht))
  have fit : Fits f B u := ⟨top 0 (mem_insert_self _ _),by simpa [count,e] using hb⟩
  obtain ⟨l,hl,minL⟩ := D.exists_min_image id ⟨u,mem_filter.mpr ⟨hu,fit⟩⟩
  refine ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2,?_⟩
  intro t ht
  obtain ⟨v,hv,v0,vt,eq⟩ := endpoint f ht.1
  have ok : Fits f B v := ⟨v0,by simpa [count,eq] using ht.2⟩
  exact le_trans (minL v (mem_filter.mpr ⟨hv,ok⟩)) vt

/-- Any lower nonnegative price would exceed the budget. This gives
the same dual bound as the left-limit argument, even with ties. -/
theorem price_bound {f : Forest} (hf : Nonneg f) {c l a : ℝ} {n : ℕ}
    (hc : 1 < c) (h : Feasible f a n)
    (least : ∀ t, Fits f (c*(1+n:ℝ)) t → l ≤ t) :
    l * ((c-1)*(1+n:ℝ)) ≤ total f - a := by
  let D := (c-1)*(1+n:ℝ)
  have dp : 0 < D := mul_pos (sub_pos.mpr hc) (by positivity)
  have nn := sub_nonneg.mpr (captured hf h)
  by_contra! bad
  have low : (total f-a)/D < l := (div_lt_iff₀ dp).mpr bad
  obtain ⟨t,ht,tl⟩ := exists_between low
  have tn := (div_nonneg nn dp.le).trans ht.le
  have many : c*(1+n:ℝ) < count f t :=
    lt_of_not_ge (fun u => (not_le_of_gt tl) (least t ⟨tn,u⟩))
  have b := forced_opt 0 t h
  have u := captured hf (pick_spec t f).1
  have z := (div_lt_iff₀ dp).mp ht
  unfold gain at b
  unfold D at z
  push_cast at b
  linarith only [z,b,u,mul_le_mul_of_nonneg_left many.le tn]

/-- TailApprox guarantee for the least feasible price in the true grid.
The root is mandatory, so a k-node competitor selects k−1 descendants. -/
theorem tail_bound {f : Forest} (hf : Nonneg f) {c l a : ℝ} {n : ℕ}
    (hc : 1 < c) (h : Feasible f a n) (hl : 0 ≤ l)
    (least : ∀ t, Fits f (c*(1+n:ℝ)) t → l ≤ t) :
    total f - (pick l f).1 ≤ (1+1/(c-1))*(total f - a) := by
  have p := price_bound hf hc h least
  have b := forced_opt 0 l h
  unfold gain at b
  push_cast at b
  have e : l*(1+n:ℝ) ≤ (total f-a)/(c-1) := by
    rw [le_div_iff₀ (sub_pos.mpr hc)]
    linarith only [p]
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [e,b,mul_nonneg hl (Nat.cast_nonneg (α := ℝ) (count f l))]

theorem theorem7 (f : Forest) (hf : Nonneg f) (n : ℕ) {c p : ℝ} (hc : 1 < c) (hp : 1 ≤ p) :
    ∃ l ∈ grid f, Fits f (c*(1+n:ℝ)) l ∧
      ∀ a, Feasible f a n →
        (total f - (pick l f).1)^(1/p) ≤
          (1+1/(c-1))^(1/p) * (total f - a)^(1/p) := by
  have hb : (1:ℝ) ≤ c*(1+n:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨l,mem,fit,least⟩ := scan f hb
  refine ⟨l,mem,fit,fun a h => ?_⟩
  have pos := sub_pos.mpr hc
  rw [← Real.mul_rpow (by positivity) (sub_nonneg.mpr (captured hf h))]
  exact Real.rpow_le_rpow (sub_nonneg.mpr (captured hf (pick_spec l f).1))
    (tail_bound hf hc h fit.1 least) (div_nonneg zero_le_one (by linarith))

end Papers.Tree
