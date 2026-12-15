import Papers.Graph.Growth.Algorithm
namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V] {z : Ends E V} {A R : Finset V}
  {g n : ℕ} {u v : V} {p : V → ℝ} {w : E → ℝ}

def Event (z : Ends E V) (p : V → ℝ) (w : E → ℝ) (A : Finset V) (d : ℝ) :=
  (∃ x ∈ A, sub p (lit A) d x = 0) ∨
  (∃ e x y, x ∈ A ∧ x ≠ y ∧ Arc z e x y ∧ sub w (rate z A) d e = 0)

theorem active_end {e : E} (h : 0 < rate z A e) :
    ∃ x y, x ∈ A ∧ x ≠ y ∧ Arc z e x y := by
  have ne : (z e).1 ≠ (z e).2 := by intro q; simp [rate,q] at h
  by_cases a : (z e).1 ∈ A
  · exact ⟨_,_,a,ne,.inl rfl⟩
  have b : (z e).2 ∈ A := by by_contra no; simp [rate,lit,a,no] at h
  exact ⟨_,_,b,ne.symm,.inr rfl⟩

theorem earliest [Fintype E] (z : Ends E V) (h : Valid p w A) (ha : A.Nonempty) :
    ∃ d, Jump z p w A d ∧ Event z p w A d := by
  classical
  let es := Finset.univ.filter fun e => 0 < rate z A e
  let D := A.image p ∪ es.image (fun e => w e / rate z A e)
  have nonempty : D.Nonempty := (ha.image p).mono Finset.subset_union_left
  let d := D.min' nonempty
  have mem : d ∈ D := Finset.min'_mem _ _
  have le : ∀ a ∈ D, d ≤ a := fun _ hx => Finset.min'_le D _ hx
  simp only [D,es,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and] at mem
  refine ⟨d,⟨?_,?_,?_,?_⟩,?_⟩
  · rcases mem with ⟨x,_,eq⟩|⟨e,q,eq⟩
    · rw [← eq]; exact h.pos _
    rw [← eq]; exact div_nonneg (h.cost _) q.le
  · intro x
    by_cases a : x ∈ A
    · have b := le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p a))
      simpa [sub,lit,a] using sub_nonneg.mpr b
    simp [sub,lit,a,h.sleep x a]
  · intro e
    rcases (rate_pos z A e).eq_or_lt with q|q
    · simpa [sub,← q] using h.cost e
    have b := le _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun e => w e / rate z A e) (show e ∈ es from Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)))
    exact sub_nonneg.mpr ((le_div_iff₀ q).mp b)
  · intro x a; simp [sub,lit,a,h.sleep x a]
  rcases mem with ⟨x,a,eq⟩|⟨e,q,eq⟩
  · exact Or.inl ⟨x,a,by simp [sub,lit,a,eq]⟩
  obtain ⟨x,y,hx,ne,b⟩ := active_end q
  exact Or.inr ⟨e,x,y,hx,ne,b,sub_eq_zero.mpr ((div_eq_iff q.ne').mp eq)⟩

def Within (z : Ends E V) (R : Finset V) :=
  ∀ e, (z e).1 ∈ R ∧ (z e).2 ∈ R

theorem fewer (bound : Within z R) (ne : u ≠ v) (hu : u ∈ R) :
    Within (fuse z u v) (R.erase v) := by
  have q (x : V) (hx : x ∈ R) : bucket u v x ∈ R.erase v :=
    Finset.mem_erase.mpr ⟨bucket_ne ne _,by unfold bucket; split <;> assumption⟩
  exact fun e => ⟨q _ (bound e).1,q _ (bound e).2⟩

theorem exists_run [Fintype E] (bound : Within z R) (subR : A ⊆ R)
    (init : Valid p w A) (hg : g ≤ A.card) (fuel : A.card+R.card ≤ n) :
    ∃ s l j, Run g z p w A s l j ∧ j+2*g ≤ n := by
  induction n generalizing z R p w A with
  | zero =>
    have e : A.card = g := by omega
    exact ⟨_,_,_,.stop e,by omega⟩
  | succ n ih =>
    rcases hg.eq_or_lt with eq|more
    · have le := Finset.card_le_card subR
      exact ⟨_,_,_,.stop eq.symm,by omega⟩
    obtain ⟨d,jump,hit⟩ := earliest z init (Finset.card_pos.mp (by omega))
    rcases hit with ⟨x,hx,eq⟩|⟨e,x,y,hx,ne,a,eq⟩
    · have sz := Finset.card_erase_of_mem hx
      obtain ⟨s,l,j,h,b⟩ := ih bound ((Finset.erase_subset x A).trans subR)
        (expire jump.2 eq) (by omega) (by omega)
      exact ⟨_,_,_,.drop more jump hx eq h,by omega⟩
    have hy : y ∈ R := by
      have t := bound e
      rcases a with q|q <;> rw [q] at t
      · exact t.2
      exact t.1
    have sz := Finset.card_erase_of_mem hy
    have yr := Finset.card_pos.mpr (show R.Nonempty from ⟨y,hy⟩)
    have a1 := Finset.card_erase_le (s := A) (a := y)
    have a2 : A.card ≤ (A.erase y).card+1 := by
      by_cases b : y ∈ A
      · have := Finset.card_erase_of_mem b; omega
      simp [Finset.erase_eq_of_not_mem b]
    obtain ⟨s,l,j,h,b⟩ := ih (fewer bound ne (subR hx)) (Finset.erase_subset_erase y subR)
      (contract jump.2 hx ne) (by omega) (by omega)
    exact ⟨_,_,_,.join more jump hx ne a eq h,by omega⟩

theorem solve [Fintype E] [Fintype V] (z : Ends E V)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ e, 0 ≤ w e) (hg : g ≤ Fintype.card V) :
    ∃ s l n, Run g z p w Finset.univ s l n ∧ n+2*g ≤ 2*Fintype.card V ∧
      Result z g p w Finset.univ s l := by
  have init : Valid p w Finset.univ := ⟨hp,hw,by simp⟩
  obtain ⟨s,l,n,h,b⟩ := exists_run (z := z) (R := Finset.univ)
    (fun _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩) (Finset.Subset.refl _)
    init (by simpa using hg : g ≤ _) (show _ ≤ 2*Fintype.card V by simp [two_mul])
  exact ⟨s,l,n,h,b,correctness h init⟩
end
end Papers.Graph.Growth
