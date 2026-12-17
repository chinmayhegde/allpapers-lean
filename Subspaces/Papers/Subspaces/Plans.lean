import Papers.Subspaces.Harvest
import Papers.Subspaces.Dictionary

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

structure Plan (n : ℕ) where
  cost : ℕ
  space : Submodule ℝ (Graph.Vec (Fin n × Fin n))
  valid : Hist univ cost space

theorem Plan.size (p : Plan n) : p.cost ≤ n*n := by
  simpa using p.valid.bounds.2

def value (x : Img) (p : Plan n) := mass x p.space

theorem finite_plans (n : ℕ) : Finite (Plan n) := by
  classical
  let f := fun p : Plan n => (encode p.valid whole).choose
  let g : Plan n → Σ i : Fin (n*n+1), Fin i.val → Code n :=
    fun p => ⟨⟨p.cost,Nat.lt_succ_of_le p.size⟩,f p⟩
  apply Finite.of_injective g
  intro p q e
  have eq : p.cost = q.cost := congrArg (fun z => z.1.val) e
  have h := (encode p.valid whole).choose_spec
  have k := (encode q.valid whole).choose_spec
  have r := congrArg (fun z : Σ i : Fin (n*n+1), Fin i.val → Code n => dictionary z.2) e
  change dictionary (f p) = dictionary (f q) at r
  have same := h.symm.trans (r.trans k)
  cases p
  cases q
  congr

def plain (hn : 0 < n) : Plan n :=
  ⟨1,block univ,.leaf (by
    have : NeZero n := ⟨hn.ne'⟩
    exact univ_nonempty)⟩

/-- Specification (24) with the physical price, before normalization. -/
def PriceOracle (x : Img) (α : ℝ) (O : ℝ → Plan n) :=
  ∀ t : ℝ, 0 ≤ t → ∀ w : Plan n,
    value x w - t*w.cost ≤ value x (O t) - t/α*(O t).cost

theorem exact_oracle (x : Img) (hn : 0 < n) {α : ℝ} (ha : 1 ≤ α) :
    ∃ O, PriceOracle x α O := by
  classical
  letI := finite_plans n
  letI := Fintype.ofFinite (Plan n)
  letI : Nonempty (Plan n) := ⟨plain hn⟩
  let f := fun t : ℝ => fun w : Plan n => value x w - t*w.cost
  choose O _ best using fun t => exists_max_image univ (f t) univ_nonempty
  refine ⟨O,fun t ht w => (best t w (mem_univ _)).trans ?_⟩
  unfold f
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (div_le_self ht ha) (by positivity)) _

/-- A single pixel is a box. Four cuts plus the interior leaf suffice. -/
theorem pixel (x : Img) (p : Cell) :
    ∃ w : Plan n, w.cost ≤ 5 ∧ ‖x p‖^2 ≤ value x w := by
  have box : Box ({p} : Finset Cell) := by
    refine ⟨p.1.val,p.1.val+1,p.2.val,p.2.val+1,fun q => ?_⟩
    simp only [mem_singleton,Prod.ext_iff,Fin.ext_iff]
    omega
  obtain ⟨j,W,h,g,le⟩ := surround (.leaf (singleton_nonempty p)) box
  have a : tile {p} ∈ W := le (Submodule.subset_span (Set.mem_singleton _))
  have b : ⟪x-P W x,tile {p}⟫_ℝ = 0 := W.orthogonalProjection_inner_eq_zero _ _ a
  have e : x p = P W x p := by
    simpa [PiLp.inner_apply,tile,ite_mul,sub_eq_zero] using b
  refine ⟨⟨j,W,h⟩,g,?_⟩
  change ‖x p‖^2 ≤ ‖P W x‖^2
  rw [e,PiLp.norm_sq_eq_of_L2]
  exact single_le_sum (f := fun i => ‖P W x i‖^2) (fun _ _ => sq_nonneg _) (mem_univ p)

theorem proxy (x : Img) (hn : 0 < n) :
    ∃ w : Plan n, w.cost ≤ 5 ∧ ‖x‖^2 ≤ (n:ℝ)*n*value x w := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨p,_,best⟩ := exists_max_image univ (fun p => ‖x p‖^2) univ_nonempty
  obtain ⟨w,g,b⟩ := pixel x p
  refine ⟨w,g,?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  exact (sum_le_sum (fun i hi => (best i hi).trans b)).trans_eq (by simp [nsmul_eq_mul])

end
end Papers.Subspaces.Grid
