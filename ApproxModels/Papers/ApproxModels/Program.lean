import Papers.ApproxModels.Completion

open Finset Real Papers.Graph
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

def moves (p : Track h w) : ℕ :=
  ∑ j : Fin w, ((p j.castSucc).val - (p j.succ).val + ((p j.succ).val - (p j.castSucc).val))

theorem moves_eq (p : Track h w) : (moves p : ℝ) = distSum p (fun _ => 1) := by
  unfold moves distSum
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  dsimp [gap]
  generalize (p j.castSucc).val = a
  generalize (p j.succ).val = b
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos
      (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (by exact_mod_cast h))]
    ring

def value (μ : Grid h w → ℝ) (S : Finset (Grid h w)) := ∑ x ∈ S, μ x

def quota (B : ℝ) (i : ℕ) := ⌊B/(i+1:ℝ)⌋₊

def Best (μ : Grid h w → ℝ) (D : Finset (Grid h w)) (b : ℕ) (p : Track h w) :=
  moves p ≤ b ∧ ∀ q, moves q ≤ b →
    value μ (traceSet q \ D) ≤ value μ (traceSet p \ D)

variable {b : ℕ}

def toll (i j : Fin h) := (i.val-j.val)+(j.val-i.val)
def rest (p : Track h (w+1)) : Track h w := fun j => p j.succ
def prepend (i : Fin h) (p : Track h w) : Track h (w+1) := Fin.cons i p
def reward (X : Grid h w → ℝ) (p : Track h w) := ∑ j, X (j,p j)
def later (X : Grid h (w+1) → ℝ) : Grid h w → ℝ := fun v => X (v.1.succ,v.2)

@[simp] theorem prepend_zero (i : Fin h) (p : Track h w) : prepend i p 0 = i := rfl
@[simp] theorem rest_prepend (i : Fin h) (p : Track h w) : rest (prepend i p) = p := by
  funext k
  simp [rest,prepend]

theorem split_moves (p : Track h (w+1)) :
    moves p = toll (p 0) (rest p 0) + moves (rest p) := by
  unfold moves
  rw [Fin.sum_univ_succ]
  simp [toll,rest,Fin.succ_castSucc]

theorem split_reward (X : Grid h (w+1) → ℝ) (p : Track h (w+1)) :
    reward X p = X (0,p 0) + reward (later X) (rest p) := by
  unfold reward
  rw [Fin.sum_univ_succ]
  rfl

abbrev Table (h w b : ℕ) := Fin h → Fin (b+1) → ℝ × Track h w

def Correct (X : Grid h w → ℝ) (T : Table h w b) :=
  ∀ i d, (T i d).2 0 = i ∧ moves (T i d).2 ≤ d.val ∧
    (T i d).1 = reward X (T i d).2 ∧
    ∀ p, p 0 = i → moves p ≤ d.val → reward X p ≤ (T i d).1

def remaining (d : Fin (b+1)) (i j : Fin h) : Fin (b+1) :=
  ⟨d.val - toll i j,by omega⟩

/-- Each entry of the new layer inspects only h candidates, all in the
previous layer. The stored suffix can be shared as a back pointer. -/
theorem layer (X : Grid h (w+1) → ℝ) (T : Table h w b) (good : Correct (later X) T) :
    ∃ U : Table h (w+1) b, Correct X U ∧ ∀ i d, ∃ j, toll i j ≤ d.val ∧
      U i d = (X (0,i) + (T j (remaining d i j)).1,prepend i (T j (remaining d i j)).2) ∧
      ∀ k, toll i k ≤ d.val → (T k (remaining d i k)).1 ≤ (T j (remaining d i j)).1 := by
  have ex (i : Fin h) (d : Fin (b+1)) :
      ∃ j, toll i j ≤ d.val ∧
        ∀ k, toll i k ≤ d.val → (T k (remaining d i k)).1 ≤ (T j (remaining d i j)).1 := by
    obtain ⟨j,hj,cmp⟩ := exists_max_image (univ.filter fun j => toll i j ≤ d.val)
      (fun j => (T j (remaining d i j)).1) ⟨i,by simp [toll]⟩
    exact ⟨j,(mem_filter.mp hj).2,fun k hk => cmp k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  choose next feasible cmp using ex
  let V := fun i d => T (next i d) (remaining d i (next i d))
  refine ⟨fun i d => (X (0,i)+(V i d).1,prepend i (V i d).2),?_,
    fun i d => ⟨next i d,feasible i d,rfl,cmp i d⟩⟩
  intro i d
  dsimp only [V]
  obtain ⟨first,cost,eq,_⟩ := good (next i d) (remaining d i (next i d))
  refine ⟨rfl,?_,?_,?_⟩
  · rw [split_moves,prepend_zero,rest_prepend,first]
    unfold remaining at cost ⊢
    dsimp at cost
    have := feasible i d
    omega
  · rw [split_reward,prepend_zero,rest_prepend,eq]
  · intro p firstp budget
    rw [split_moves,firstp] at budget
    rw [split_reward,firstp]
    apply add_le_add le_rfl
    apply le_trans _ (cmp i d (rest p 0) (by omega))
    exact (good (rest p 0) (remaining d i (rest p 0))).2.2.2 _ rfl
      (by simp only [remaining]; omega)

/-- A layer costs one cell write per state and one test per candidate row.
Only the previous layer is consulted. -/
inductive Tabulate (h b : ℕ) : {w : ℕ} → (Grid h w → ℝ) → Table h w b → ℕ → Prop
  | base (X : Grid h 0 → ℝ) :
      Tabulate h b X (fun i _ => (X (0,i),fun _ => i)) (h*(b+1))
  | step {w n : ℕ} (X : Grid h (w+1) → ℝ) (T : Table h w b) (U : Table h (w+1) b)
      (prev : Tabulate h b (later X) T n)
      (cells : ∀ i d, ∃ j, toll i j ≤ d.val ∧
        U i d = (X (0,i)+(T j (remaining d i j)).1,prepend i (T j (remaining d i j)).2) ∧
        ∀ k, toll i k ≤ d.val → (T k (remaining d i k)).1 ≤ (T j (remaining d i j)).1) :
      Tabulate h b X U (n+h*(b+1)*(h+1))

def work (h w b : ℕ) := h*(b+1)+w*(h*(b+1)*(h+1))

theorem build_table (X : Grid h w → ℝ) (b : ℕ) :
    ∃ T : Table h w b, Correct X T ∧ Tabulate h b X T (work h w b) := by
  induction w with
  | zero =>
    refine ⟨fun i _ => (X (0,i),fun _ => i),?_,by simpa [work] using Tabulate.base (b := b) X⟩
    intro i d
    refine ⟨rfl,by simp [moves],by simp [reward],?_⟩
    intro p e _
    simp [reward,e]
  | succ w ih =>
    obtain ⟨T,ht,prev⟩ := ih (later X)
    obtain ⟨U,hu,cells⟩ := layer X T ht
    exact ⟨U,hu,by simpa [work,Nat.succ_mul,add_assoc] using Tabulate.step X T U prev cells⟩

def zeroed (μ : Grid h w → ℝ) (D : Finset (Grid h w)) (v : Grid h w) :=
  if v ∈ D then 0 else μ v

theorem zeroed_eq (μ : Grid h w → ℝ) (D : Finset (Grid h w)) (p : Track h w) :
    value μ (traceSet p \ D) = reward (zeroed μ D) p := by
  rw [value,show traceSet p \ D = (traceSet p).filter (fun v => v ∉ D) by ext; simp,
    sum_filter,traceSet,sum_image (by intro i _ j _ e; exact (Prod.mk.inj e).1)]
  simp [reward,zeroed]

variable [NeZero h] (μ : Grid h w → ℝ)

def Found (D : Finset (Grid h w)) (b : ℕ) (p : Track h w) :=
  ∃ (T : Table h w b) (i : Fin h), Tabulate h b (zeroed μ D) T (work h w b) ∧
    p = (T i (Fin.last b)).2 ∧ ∀ j, (T j (Fin.last b)).1 ≤ (T i (Fin.last b)).1

theorem exists_best (D : Finset (Grid h w)) (b : ℕ) :
    ∃ p, Best μ D b p ∧ Found μ D b p := by
  obtain ⟨T,g,t⟩ := build_table (zeroed μ D) b
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (T i (Fin.last b)).1) univ_nonempty
  have c := g i (Fin.last b)
  refine ⟨_,⟨c.2.1,?_⟩,T,i,t,rfl,fun j => hi j (mem_univ _)⟩
  intro q hq
  rw [zeroed_eq,zeroed_eq,← c.2.2.1]
  exact ((g (q 0) (Fin.last b)).2.2.2 q rfl hq).trans (hi _ (mem_univ _))

def pick (D : Finset (Grid h w)) (b : ℕ) := Classical.choose (exists_best μ D b)

end
end Papers.ApproxModels.EMD
