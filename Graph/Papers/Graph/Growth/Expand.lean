import Papers.Graph.Growth.Forest
namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V] {z : Ends E V} {s A : Finset V} {l : List E}
  {g : ℕ} {u v : V} {f : E}

theorem preimage {x : V} (h : v ∉ s) : x ∈ expand u v s ↔ bucket u v x ∈ s := by
  by_cases e : x = v
  · subst x; unfold expand; split <;> simp_all [bucket]
  unfold expand; split <;> simp [bucket,e]

theorem splitArc {x y : V} (a : Arc (fuse z u v) f x y) :
    ∃ i j, Arc z f i j ∧ bucket u v i = x ∧ bucket u v j = y := by
  rcases a with h|h
  · exact ⟨_,_,Or.inl Prod.mk.eta.symm,congrArg Prod.fst h,congrArg Prod.snd h⟩
  exact ⟨_,_,Or.inr Prod.mk.eta.symm,congrArg Prod.snd h,congrArg Prod.fst h⟩

def appendIf (u : V) (s : Finset V) (f : E) (l : List E) := if u ∈ s then f::l else l

theorem restore (ne : u ≠ v) (edge : Arc z f u v) (h : Build (fuse z u v) s l g)
    (hv : v ∉ s) : Build z (expand u v s) (appendIf u s f l) g := by
  induction h with
  | empty => simpa [appendIf,expand] using Build.empty (z := z)
  | @root s l r x _ fresh ih =>
    simp only [Finset.mem_insert,not_or] at hv
    specialize ih hv.2
    by_cases eq : u = x
    · subst x
      simp [expand,appendIf,fresh] at ih
      simpa [expand,appendIf] using (ih.root fresh).link edge
        (Finset.mem_insert_self _ _) (by simp [hv,ne.symm])
    have nx : x ∉ expand u v s := by unfold expand; split <;> simp [Ne.symm hv.1,fresh]
    by_cases p : u ∈ s
    · simpa [expand,appendIf,eq,p,Finset.insert_comm] using ih.root nx
    simpa [expand,appendIf,eq,p] using ih.root nx
  | @link s l r e x y _ a hx hy ih =>
    simp only [Finset.mem_insert,not_or] at hv
    specialize ih hv.2
    obtain ⟨i,j,ij,hi,hj⟩ := splitArc a
    have hi' : i ∈ expand u v s := (preimage hv.2).mpr (by rwa [hi])
    have hj' : j ∉ expand u v s := fun t => hy (hj ▸ (preimage hv.2).mp t)
    have b := ih.link ij hi' hj'
    by_cases eq : u = y
    · rw [← eq] at hy hj ⊢
      simp [expand,appendIf,hy] at b
      by_cases ej : j = v
      · subst j
        have c := b.link edge.rev (Finset.mem_insert_self _ _) (by simp [ne,hy])
        simpa [expand,appendIf,Finset.insert_comm] using c
      have ju : j = u := by simpa [bucket,ej] using hj
      subst j
      simpa [expand,appendIf] using b.link edge (Finset.mem_insert_self _ _) (by simp [hv,ne.symm])
    have jv : j ≠ v := by rintro rfl; simp [bucket,eq] at hj
    have jy : j = y := by simpa [bucket,jv] using hj
    subst j
    by_cases p : u ∈ s
    · simp [appendIf,expand,p] at b
      simpa [expand,appendIf,p,Finset.insert_comm] using b.perm (List.Perm.swap f e l)
    simpa [expand,appendIf,p,eq] using b
  | perm _ perm ih =>
    apply (ih hv).perm
    unfold appendIf; split
    · exact perm.cons _
    exact perm

theorem old_tidy (hu : u ∈ A) (missing : v ∉ s)
    (t : tidy (fuse z u v) (A.erase v) s l) : tidy z A s l := by
  intro x hx off
  have b : x ≠ v := by rintro rfl; contradiction
  rw [← same_degree z l (show x ≠ u by rintro rfl; contradiction) b]
  exact t x hx (by simp [off])

theorem restore_tidy (ne : u ≠ v) (hu : u ∈ A) (edge : Arc z f u v)
    (t : tidy (fuse z u v) (A.erase v) s l)
    (keep : v ∈ A ∨ 1 ≤ sumL l (deg z v)) : tidy z A (insert v s) (f::l) := by
  intro x hx off
  rw [sum_cons]
  rcases Finset.mem_insert.mp hx with rfl|p
  · have k := keep.resolve_left off
    rcases edge with e|e <;> simp [deg,e,mark,ne.symm] <;> linarith
  have k := old_tidy hu (dormant_missing ne t) t x p off
  exact le_add_of_nonneg_of_le (by unfold deg mark; split <;> split <;> norm_num) k

end
end Papers.Graph.Growth
