import Papers.Core
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped InnerProductSpace
namespace Papers.Graph
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Vec (ι : Type) := EuclideanSpace ℝ ι
abbrev Family (ι : Type) := Finset ι → Prop

def mask (s : Finset ι) (x : Vec ι) : Vec ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm fun i => if i ∈ s then x i else 0

omit [Fintype ι] in
@[simp] theorem mask_apply (s : Finset ι) (x : Vec ι) (i : ι) :
    mask s x i = if i ∈ s then x i else 0 := rfl

def coord (s : Finset ι) : Submodule ℝ (Vec ι) where
  carrier := {x | ∀ i ∉ s, x i = 0}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

theorem restrict_mem (s : Finset ι) (x : Vec ι) : mask s x ∈ coord s := by
  intro i hi; simp [hi]

theorem fixed {s : Finset ι} {x : Vec ι} (hx : x ∈ coord s) : mask s x = x := by
  ext i
  by_cases h : i ∈ s
  · simp [h]
  simp [h,hx i h]

omit [DecidableEq ι] in
theorem inc {s t : Finset ι} (h : s ⊆ t) : coord s ≤ coord t := by
  intro x hx i hi
  exact hx i (fun h' => hi (h h'))

theorem pairing (s : Finset ι) (x v : Vec ι) (hv : v ∈ coord s) :
    ⟪mask s x,v⟫_ℝ = ⟪x,v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp [h]
  simp [hv i h]

theorem energy (s : Finset ι) (x : Vec ι) : ‖mask s x‖^2 = ∑ i ∈ s, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [mask_apply,Real.norm_eq_abs,sq_abs]
  conv_rhs => rw [← Finset.filter_mem_eq_inter (s := Finset.univ) (t := s) |>.trans
    (Finset.univ_inter s), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

theorem monotone {s t : Finset ι} (h : s ⊆ t) (x : Vec ι) :
    ‖mask s x‖^2 ≤ ‖mask t x‖^2 := by
  rw [energy,energy]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

theorem gain (s t : Finset ι) (p : Vec ι) :
    ‖mask (s ∪ t) p‖^2 = ‖mask s p‖^2 + ‖mask t (p-mask s p)‖^2 := by
  have e : mask (s ∪ t) p = mask s p + mask t (p-mask s p) := by
    ext i
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b]
  have z : ⟪mask s p,mask t (p-mask s p)⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b]
  rw [e,norm_add_sq_real,z]; ring

def Head (M T H : Family ι) (choose : Vec ι → Finset ι) : Prop :=
  ∀ p, H (choose p) ∧ ∀ s, M s → ∀ t, T t →
    ‖mask (s ∪ t) p‖^2 ≤ 14 * ‖mask (choose p) p‖^2

def boost (choose : Vec ι → Finset ι) (p : Vec ι) : ℕ → Finset ι
  | 0 => ∅
  | n+1 => let u := boost choose p n
           u ∪ choose (p-mask u p)

def unions (H : Family ι) : ℕ → Family ι
  | 0 => fun u => u = ∅
  | n+1 => fun u => ∃ v w, unions H n v ∧ H w ∧ u = v ∪ w

variable {M T H : Family ι} {choose : Vec ι → Finset ι}

theorem boost_mem (head : Head M T H choose) (p : Vec ι) (n : ℕ) :
    unions H n (boost choose p n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_,_,ih,(head _).1,rfl⟩

/-- Boosting compares with the union of the true and current supports.
The deficit in captured energy decays geometrically. -/
theorem decay (head : Head M T H choose) {s t : Finset ι} (hs : M s) (ht : T t)
    (p : Vec ι) (n : ℕ) :
    ‖mask (s ∪ t) p‖^2 - ‖mask (boost choose p n) p‖^2 ≤
      (13/14:ℝ)^n * ‖mask (s ∪ t) p‖^2 := by
  induction n with
  | zero => simp [boost,energy]
  | succ n ih =>
    let u := boost choose p n
    have grow := (head (p-mask u p)).2 s hs t ht
    have h := monotone (Finset.subset_union_right (s₁ := u) (s₂ := s ∪ t)) p
    rw [gain u] at h
    rw [boost,gain (boost choose p n),pow_succ (13/14:ℝ)]
    dsimp [u] at *
    linarith only [ih,grow,h]

theorem boosted (head : Head M T H choose) {s t : Finset ι} (hs : M s) (ht : T t)
    (p : Vec ι) :
    0.999 * ‖mask (s ∪ t) p‖ ≤ ‖mask (boost choose p 100) p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  have h : (13/14:ℝ)^100 ≤ 1-0.999^2 := by norm_num
  linarith only [decay head hs ht p 100,mul_le_mul_of_nonneg_right h
    (sq_nonneg ‖mask (s ∪ t) p‖)]
end
end Papers.Graph
