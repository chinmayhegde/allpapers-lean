import Papers.ApproxModels.IHT
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped InnerProductSpace
open Real Papers.Graph
namespace Papers.ApproxModels
noncomputable section
variable {ι F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M N L : Family ι} {H T : Vec ι → Finset ι} {A : Vec ι →ₗ[ℝ] F}
  {x old : Vec ι} {c d δ : ℝ}

open Finset

def mass (w : ℝ → ℝ) (x : Vec ι) (S : Finset ι) := ∑ i ∈ S, w (x i)

def weighted (w : ℝ → ℝ) (M L : Family ι) (a : ℝ) (H : Vec ι → Finset ι) :=
  ∀ x, down L (H x) ∧ ∀ S, M S → a*mass w x S ≤ mass w x (H x)

theorem split_mass {w : ℝ → ℝ} (hw : w 0 = 0) (x : Vec ι) (S U : Finset ι) :
    mass w x (S ∪ U) = mass w x S + mass w (x-mask S x) U := by
  have eq : mass w (x-mask S x) U = mass w x (U \ S) := by
    unfold mass
    rw [show U \ S = U.filter (fun i => i ∉ S) by ext; simp,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [h,hw]
  rw [eq,mass,mass,mass,← sum_union disjoint_sdiff,union_sdiff_self_eq_union]

/-- Each successor evaluates H on one signed residual, then merges the answer. -/
inductive Calls (H : Vec ι → Finset ι) (x : Vec ι) : ℕ → Finset ι → Prop
  | start : Calls H x 0 ∅
  | step {n S} : Calls H x n S → Calls H x (n+1) (S ∪ H (x-mask S x))

theorem boost_power {w : ℝ → ℝ} (hw : w 0 = 0) (hn : ∀ z, 0 ≤ w z)
    (hh : weighted w M L c H) (hc : 0 ≤ c) (hu : c ≤ 1) (t : ℕ) :
    weighted w M (unions L t) (1-(1-c)^t) (fun x => boost H x t) ∧
      ∀ x, Calls H x t (boost H x t) := by
  induction t with
  | zero =>
    exact ⟨fun x => ⟨⟨∅,rfl,Subset.refl _⟩,fun S _ => by simp [boost,mass]⟩,fun _ => .start⟩
  | succ n ih =>
    refine ⟨fun x => ?_,fun x => .step (ih.2 x)⟩
    let S := boost H x n
    let r := x-mask S x
    obtain ⟨⟨U,hU,sub⟩,prev⟩ := ih.1 x
    obtain ⟨⟨V,hV,sub'⟩,head⟩ := hh r
    refine ⟨⟨U ∪ V,⟨U,V,hU,hV,rfl⟩,union_subset_union sub sub'⟩,fun W hW => ?_⟩
    have mono : mass w x W ≤ mass w x (S ∪ W) :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun i _ _ => hn _)
    change _ ≤ mass w x (S ∪ H r)
    rw [split_mass hw] at mono
    rw [split_mass hw,pow_succ]
    change mass w x W ≤ mass w x S + mass w r W at mono
    have pr : (1-(1-c)^n)*mass w x W ≤ mass w x S := prev W hW
    change _ ≤ mass w x S + mass w r (H r)
    linarith only [head W hW,mul_le_mul_of_nonneg_left mono hc,
      mul_le_mul_of_nonneg_left pr (sub_nonneg.mpr hu)]

def lp (p : ℝ) (x : Vec ι) (S : Finset ι) := (mass (fun z => |z|^p) x S)^(p⁻¹)

def lpHead (p : ℝ) (M L : Family ι) (c : ℝ) (H : Vec ι → Finset ι) :=
  ∀ x, down L (H x) ∧ ∀ S, M S → c*lp p x S ≤ lp p x (H x)

omit [DecidableEq ι] [Fintype ι] in
theorem lp_equiv {p : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    lpHead p M L c H ↔ weighted (fun z => |z|^p) M L (c^p) H := by
  have h (x : Vec ι) (S : Finset ι) : 0 ≤ mass (fun z => |z|^p) x S :=
    sum_nonneg (fun i _ => by positivity)
  have hn (x : Vec ι) (S : Finset ι) : 0 ≤ lp p x S := rpow_nonneg (h x S) _
  unfold lpHead weighted
  apply forall_congr'
  intro x
  apply and_congr_right
  intro _
  apply forall_congr'
  intro S
  apply forall_congr'
  intro _
  rw [← rpow_le_rpow_iff (mul_nonneg hc (hn x S)) (hn x (H x)) hp,mul_rpow hc (hn _ _),
    lp,lp,rpow_inv_rpow (h _ _) hp.ne',rpow_inv_rpow (h _ _) hp.ne']

theorem boost_lp {p : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hu : c ≤ 1)
    (hh : lpHead p M L c H) (t : ℕ) :
    lpHead p M (unions L t) ((1-(1-c^p)^t)^(p⁻¹)) (fun x => boost H x t) ∧
      ∀ x, Calls H x t (boost H x t) := by
  have h : 0 < p := by linarith
  have a : 0 ≤ c^p := by positivity
  have b : c^p ≤ 1 := rpow_le_one hc.le hu h.le
  have g := boost_power (w := fun z => |z|^p) (by simp [h.ne']) (fun z => by positivity)
    ((lp_equiv h hc.le).mp hh) a b t
  have z : 0 ≤ 1-(1-c^p)^t := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  rw [lp_equiv h (rpow_nonneg z _),rpow_inv_rpow z h.ne']
  exact g

theorem boost_two (hh : selector M L c H) (hc : 0 < c) (hu : c ≤ 1) (t : ℕ) :
    selector M (unions L t) (√(1-(1-c^2)^t)) (fun x => boost H x t) := by
  have h : weighted (fun z => z^2) M L (c^2) H := by
    intro x
    refine ⟨(hh x).1,fun S hS => ?_⟩
    have q := pow_le_pow_left₀ (by positivity) ((hh x).2 S hS) 2
    rw [mul_pow,energy,energy] at q
    exact q
  have b : c^2 ≤ 1 := by nlinarith
  have g := (boost_power (by simp) (fun z => sq_nonneg z) h (sq_nonneg _) b t).1
  intro x
  refine ⟨(g x).1,fun S hS => ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have z : 0 ≤ 1-(1-c^2)^t := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by nlinarith))
  rw [mul_pow,sq_sqrt z,energy,energy]
  exact (g x).2 S hS

end
end Papers.ApproxModels
