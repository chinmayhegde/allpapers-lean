import Papers.Graph.Growth.Charge
import Papers.Graph.Growth.Expand

namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] {z : Ends E V} {s A : Finset V}
  {l : List E} {g : ℕ} {u v : V} {f : E} {p : V → ℝ} {w : E → ℝ}

def pool (p : V → ℝ) (u v : V) (x : V) :=
  p x + (if x = u then p v else 0) - (if x = v then p v else 0)

theorem loss_pool (p : V → ℝ) (u : V) (hv : v ∉ s) :
    loss (pool p u v) s = loss p (expand u v s) := by
  have eq : loss (pool p u v) s =
      loss p s + (if u ∈ s then 0 else p v) - p v := by
    unfold loss pool
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    by_cases h : u ∈ s <;> simp [hv,h]
  rw [eq]
  by_cases h : u ∈ s
  · simp only [expand,h,ite_true,add_zero]
    have same : (Finset.univ \ s).erase v = Finset.univ \ insert v s := by
      ext; simp
    unfold loss
    rw [← same,← Finset.sum_erase_eq_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩)]
  simp [expand,h]

theorem competitor (p0 : ∀ x, 0 ≤ p x) (ne : u ≠ v) (s : Finset V) :
    loss (pool p u v) (s.image (bucket u v)) ≤ loss p s := by
  have n : v ∉ s.image (bucket u v) := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    exact bucket_ne ne x hx
  rw [loss_pool p u n]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
    intro x hx
    exact (preimage n).mpr (Finset.mem_image_of_mem _ hx)
  exact fun x _ _ => p0 x

/-- On the reverse pass retain the formerly sleeping child precisely if
some external edge needs it. A live child is retained unconditionally
when the fused vertex survives. -/
def keep (z : Ends E V) (A s : Finset V) (l : List E) (u v : V) : Prop :=
  u ∈ s ∧ (v ∈ A ∨ 1 ≤ sumL l (deg z v))

open Classical in
def unwind (z : Ends E V) (A : Finset V) (u v : V) (f : E) (s : Finset V) (l : List E) :=
  if keep z A s l u v then (insert v s,f::l) else (s,l)

structure Result (z : Ends E V) (g : ℕ) (p : V → ℝ) (w : E → ℝ) (A s : Finset V)
    (l : List E) : Prop where
  built : Build z s l g
  pruned : tidy z A s l
  optimal : Wins z g p w s l

theorem undo (ne : u ≠ v) (hu : u ∈ A) (edge : Arc z f u v)
    (zero : w f = 0) (p0 : ∀ x, 0 ≤ p x) (off : ∀ x, x ∉ A → p x = 0)
    (rec : Result (fuse z u v) g (pool p u v) w (A.erase v) s l) :
    let out := unwind z A u v f s l
    Result z g p w A out.1 out.2 := by
  have hv := dormant_missing ne rec.pruned
  have win : Wins z g p w (expand u v s) l := by
    intro t m r c b
    have a := rec.optimal _ _ _ (shrink u v c) b
    rw [loss_pool p u hv] at a
    linarith only [a,competitor p0 ne t]
  unfold unwind
  split
  next k =>
    obtain ⟨mem,choice⟩ := k
    have h := restore ne edge rec.built hv
    simp only [expand,appendIf,mem,ite_true] at win h
    refine ⟨h,restore_tidy ne hu edge rec.pruned choice,?_⟩
    intro t m r c b
    simpa [zero] using win t m r c b
  next k =>
    have avoid : ∀ e ∈ l, (z e).1 ≠ v ∧ (z e).2 ≠ v := by
      by_cases a : u ∈ s
      · exact no_touch (lt_of_not_ge (fun b => k ⟨a,.inr b⟩))
      intro e he
      obtain ⟨x,y⟩ := no_incident rec.built a e he
      simp only [fuse,bucket] at x y
      constructor
      · intro d; simp [d] at x
      intro d; simp [d] at y
    refine ⟨unaltered rec.built avoid,old_tidy hu hv rec.pruned,?_⟩
    have eq : loss p (expand u v s) = loss p s := by
      rw [← loss_pool p u hv]
      by_cases a : u ∈ s
      · have z0 := off v (fun b => k ⟨a,.inl b⟩)
        simp [loss,pool,z0]
      rw [loss_pool p u hv]; simp [expand,a]
    intro t m r c b
    have q := win t m r c b
    rw [eq] at q
    exact q

end
end Papers.Graph.Growth
