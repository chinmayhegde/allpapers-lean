import Papers.Core

namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V]

abbrev Ends (E V : Type) := E → V × V

def Arc (z : Ends E V) (e : E) (x y : V) :=
  z e = (x,y) ∨ z e = (y,x)

omit [DecidableEq V] in
theorem Arc.rev {z : Ends E V} {e x y} (h : Arc z e x y) : Arc z e y x := h.symm

def mark (u v : V) : ℝ := if u = v then 1 else 0
def deg (z : Ends E V) (v : V) (e : E) := mark v (z e).1 + mark v (z e).2
def sumL (l : List E) (w : E → ℝ) := (l.map w).sum

@[simp] theorem sum_nil (w : E → ℝ) : sumL [] w = 0 := rfl
@[simp] theorem sum_cons (w : E → ℝ) (e : E) (l : List E) :
    sumL (e::l) w = w e + sumL l w := by simp [sumL]
theorem sum_perm {l m : List E} (h : l.Perm m) (w : E → ℝ) :
    sumL l w = sumL m w := (h.map w).sum_eq
theorem sum_eq {l : List E} {a b : E → ℝ} (h : ∀ e ∈ l, a e = b e) :
    sumL l a = sumL l b := by unfold sumL; rw [List.map_congr_left h]

/-- Oriented attachment in an undirected multigraph. Only the construction
order matters. We can store selected edge IDs in any order. -/
inductive Build (z : Ends E V) : Finset V → List E → ℕ → Prop
  | empty : Build z ∅ [] 0
  | root {s l r x} : Build z s l r → x ∉ s → Build z (insert x s) l (r+1)
  | link {s l r e x y} : Build z s l r → Arc z e x y → x ∈ s → y ∉ s →
      Build z (insert y s) (e::l) r
  | perm {s l m r} : Build z s l r → l.Perm m → Build z s m r

/-- Comparators may acquire repeated vertices or loops under contraction. -/
inductive Cover (z : Ends E V) : Finset V → List E → ℕ → Prop
  | empty : Cover z ∅ [] 0
  | root {s l r x} : Cover z s l r → Cover z (insert x s) l (r+1)
  | link {s l r e x y} : Cover z s l r → Arc z e x y → x ∈ s →
      Cover z (insert y s) (e::l) r

variable {z : Ends E V} {s : Finset V} {l : List E} {g : ℕ} {u v : V}

theorem ends_mem (h : Build z s l g) :
    ∀ e ∈ l, (z e).1 ∈ s ∧ (z e).2 ∈ s ∧ (z e).1 ≠ (z e).2 := by
  induction h with
  | empty => simp
  | root _ _ ih =>
    intro e he
    obtain ⟨a,b,c⟩ := ih e he
    exact ⟨Finset.mem_insert_of_mem a,Finset.mem_insert_of_mem b,c⟩
  | @link s l r e x y _ a hx hy ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · have ne : x ≠ y := by rintro rfl; contradiction
      rcases a with h|h <;> simp [h,hx,ne,Ne.symm ne]
    obtain ⟨a,b,c⟩ := ih f hf
    exact ⟨Finset.mem_insert_of_mem a,Finset.mem_insert_of_mem b,c⟩
  | perm _ h ih => exact fun e he => ih e (h.mem_iff.mpr he)

def tidy (z : Ends E V) (A s : Finset V) (l : List E) :=
  ∀ v ∈ s, v ∉ A → 2 ≤ sumL l (deg z v)

def bucket (u v x : V) := if x = v then u else x
def fuse (z : Ends E V) (u v : V) : Ends E V :=
  fun e => (bucket u v (z e).1,bucket u v (z e).2)
def expand (u v : V) (s : Finset V) := if u ∈ s then insert v s else s

theorem bucket_ne (ne : u ≠ v) (x : V) : bucket u v x ≠ v := by
  unfold bucket; split <;> assumption

theorem shrink (u v : V) (h : Cover z s l g) :
    Cover (fuse z u v) (s.image (bucket u v)) l g := by
  induction h with
  | empty => simpa using Cover.empty (z := fuse z u v)
  | root _ ih => rw [Finset.image_insert]; exact ih.root
  | @link s l g e x y _ a hx ih =>
    rw [Finset.image_insert]
    apply ih.link (x := bucket u v x) _ (Finset.mem_image_of_mem _ hx)
    rcases a with a|a <;> simp [Arc,fuse,a]

theorem no_incident (h : Build z s l g) (hv : v ∉ s) :
    ∀ e ∈ l, (z e).1 ≠ v ∧ (z e).2 ≠ v := by
  intro e he
  obtain ⟨a,b,_⟩ := ends_mem h e he
  exact ⟨fun t => hv (t ▸ a),fun t => hv (t ▸ b)⟩

theorem degree_zero (avoids : ∀ e ∈ l, (z e).1 ≠ v ∧ (z e).2 ≠ v) :
    sumL l (deg z v) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := avoids e (by simp)
    rw [sum_cons,ih (fun f hf => avoids f (by simp [hf]))]
    simp [deg,mark,Ne.symm a,Ne.symm b]

theorem same_degree (z : Ends E V) (l : List E) {x : V} (a : x ≠ u) (b : x ≠ v) :
    sumL l (deg (fuse z u v) x) = sumL l (deg z x) := by
  have aux (y : V) : mark x (bucket u v y) = mark x y := by
    by_cases h : y = v
    · simp [h,bucket,mark,a,b]
    simp [bucket,h]
  apply sum_eq
  intro e _
  simp [deg,fuse,aux]

theorem dormant_missing (ne : u ≠ v) {A : Finset V}
    (h : tidy (fuse z u v) (A.erase v) s l) : v ∉ s := by
  intro hv
  have p := h v hv (by simp)
  rw [degree_zero (fun _ _ => ⟨bucket_ne ne _,bucket_ne ne _⟩)] at p
  norm_num at p

theorem no_touch {v : V} (h : sumL l (deg z v) < 1) :
    ∀ e ∈ l, (z e).1 ≠ v ∧ (z e).2 ≠ v := by
  have pos (m : List E) : 0 ≤ sumL m (deg z v) := by
    induction m with
    | nil => simp
    | cons e m ih => rw [sum_cons]; apply add_nonneg _ ih; unfold deg mark; split <;> split <;> linarith
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [sum_cons] at h
    have a := pos l
    have b : (z e).1 ≠ v ∧ (z e).2 ≠ v ∧ sumL l (deg z v) < 1 := by
      unfold deg mark at h a ⊢
      split at h <;> split at h <;> first | linarith | exact ⟨Ne.symm (by assumption),Ne.symm (by assumption),by linarith⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ⟨b.1,b.2.1⟩
    exact ih b.2.2 f hf

theorem unaltered (h : Build (fuse z u v) s l g)
    (avoid : ∀ e ∈ l, (z e).1 ≠ v ∧ (z e).2 ≠ v) : Build z s l g := by
  induction h with
  | empty => exact .empty
  | root _ n ih => exact .root (ih avoid) n
  | @link s l r e x y _ a hx hy ih =>
    obtain ⟨p,q⟩ := avoid e (by simp)
    have eq : fuse z u v e = z e := by simp [fuse,bucket,p,q]
    unfold Arc at a
    rw [eq] at a
    exact .link (ih (fun f hf => avoid f (by simp [hf]))) a hx hy
  | perm _ perm ih => exact .perm (ih (fun f hf => avoid f (perm.mem_iff.mp hf))) perm

end
end Papers.Graph.Growth
