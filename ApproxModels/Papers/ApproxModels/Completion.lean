import Papers.ApproxModels.Unstack
import Papers.ApproxModels.Transport
import Mathlib.Data.Fin.Tuple.Sort

open Finset Papers.Graph
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s r h w : ℕ}

def model (s : ℕ) (B : ℝ) : Family (Grid h w) :=
  fun S => ∃ Q : Paths s h w, emd Q ≤ B ∧ S = sites Q

def traceSet (p : Track h w) : Finset (Grid h w) := univ.image fun j => (j,p j)

def footprint (P : Fleet s h w) : Finset (Grid h w) := univ.biUnion fun i => traceSet (P i)

theorem hit (P : Fleet s h w) (v : Grid h w) :
    v ∈ footprint P ↔ v.2 ∈ load P v.1 := by
  obtain ⟨t,x⟩ := v
  simp [footprint,traceSet,load]

def strands (Q : Paths s h w) : Fleet s h w := fun i j => Q j i

theorem exact_sites (Q : Paths s h w) : footprint (strands Q) = sites Q := by
  ext ⟨t,x⟩
  simp [hit,load,strands,sites]

theorem exact_fare (Q : Paths s h w) : fare (strands Q) = emd Q := by
  simp only [fare,bill,distSum,one_mul,gap,strands,emd,cost,travel,Equiv.Perm.one_apply]
  rw [sum_comm]

/-- Sort each column separately. The old labels induce a matching
between successive sorted columns that witnesses the cost bound. -/
theorem sort_columns (Q : Fleet s h w) (free : ∀ t, Free Q t) :
    ∃ R : Paths s h w, footprint Q = sites R ∧ emd R ≤ fare Q := by
  let f := fun t i => Q i t
  let σ := fun t => Tuple.sort (f t)
  have sm (t) : StrictMono (f t ∘ σ t) := by
    intro i j lt
    exact lt_of_le_of_ne (Tuple.monotone_sort (f t) lt.le)
      (fun e => lt.ne ((σ t).injective (free t e)))
  let R : Paths s h w := fun t => ⟨⟨f t ∘ σ t,(sm t).injective⟩,fun {_ _} => (sm t).le_iff_le⟩
  refine ⟨R,?_,?_⟩
  · rw [← exact_sites]
    ext ⟨t,x⟩
    simp only [hit,load,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(σ t).symm i,show Q (σ t ((σ t).symm i)) t = Q i t by rw [Equiv.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ t i,rfl⟩
  · let π : Matching s w := fun j => (σ j.castSucc).trans (σ j.succ).symm
    apply le_trans (emd_min R π)
    unfold fare bill distSum
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    apply le_of_eq
    unfold travel
    dsimp only
    apply Fintype.sum_equiv (σ j.castSucc)
    intro i
    rw [one_mul]
    change gap (Q (σ j.castSucc i) j.castSucc)
      (Q (σ j.succ ((σ j.succ).symm (σ j.castSucc i))) j.succ) = _
    rw [Equiv.apply_symm_apply]

theorem complete (P : Fleet s h w) (cap : s ≤ h) {B : ℝ} (budget : fare P ≤ B) :
    down (model s B) (footprint P) := by
  obtain ⟨Q,hq,b,free⟩ := unstack P cap
  obtain ⟨R,e,c⟩ := sort_columns Q free
  refine ⟨footprint Q,⟨R,c.trans (b.trans budget),e⟩,fun v hv => ?_⟩
  exact (hit Q v).mpr (hq v.1 ((hit P v).mp hv))

def joinFleet (P : Fleet s h w) (Q : Fleet r h w) : Fleet (s+r) h w :=
  Sum.elim P Q ∘ finSumFinEquiv.symm

theorem join_fare (P : Fleet s h w) (Q : Fleet r h w) :
    fare (joinFleet P Q) = fare P + fare Q := by
  unfold fare bill
  rw [← Equiv.sum_comp (finSumFinEquiv (m := s) (n := r)), Fintype.sum_sum_type]
  simp [joinFleet]

theorem theorem24 {S : Finset (Grid h w)} {B C : ℝ} (cap : s+r ≤ h)
    (hs : joins (model s B) (model r C) S) : down (model (s+r) (B+C)) S := by
  obtain ⟨_,_,⟨P,hp,rfl⟩,⟨Q,hq,rfl⟩,rfl⟩ := hs
  have b := complete (joinFleet (strands P) (strands Q)) cap
    (B := B+C) (by rw [join_fare,exact_fare,exact_fare]; exact add_le_add hp hq)
  rw [← exact_sites,← exact_sites Q]
  obtain ⟨T,v,hT⟩ := b
  refine ⟨T,v,?_⟩
  intro x hx
  apply hT
  rw [hit,load,mem_image]
  rcases mem_union.mp hx with u|u
  · obtain ⟨i,_,e⟩ := mem_image.mp ((hit _ _).mp u)
    exact ⟨finSumFinEquiv (Sum.inl i),mem_univ _,by simpa [joinFleet] using e⟩
  · obtain ⟨i,_,e⟩ := mem_image.mp ((hit _ _).mp u)
    exact ⟨finSumFinEquiv (Sum.inr i),mem_univ _,by simpa [joinFleet] using e⟩

/-- Without capacity even the union of the same one-site support fails. -/
theorem overflow :
    joins (model 1 0) (model 1 0) (univ : Finset (Grid 1 0)) ∧
    ¬down (model 2 0) (univ : Finset (Grid 1 0)) := by
  let Q : Paths 1 1 0 := fun _ => (OrderIso.refl (Fin 1)).toOrderEmbedding
  have h : model 1 0 (univ : Finset (Grid 1 0)) := by
    refine ⟨Q,by simp [emd,cost],?_⟩
    ext ⟨a,b⟩
    exact iff_of_true (mem_univ _) (mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩)
  refine ⟨⟨_,_,h,h,by simp⟩,?_⟩
  rintro ⟨_,⟨R,_,_⟩,_⟩
  have := Fintype.card_le_of_injective _ (R 0).injective
  simp at this

end
end Papers.ApproxModels.EMD
