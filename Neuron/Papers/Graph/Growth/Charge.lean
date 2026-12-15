import Papers.Graph.Growth.Forest
namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V] {z : Ends E V} {s A : Finset V} {l : List E}
  {g : ℕ}

def lit (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0
def rate (z : Ends E V) (A : Finset V) (e : E) :=
  if (z e).1 = (z e).2 then 0 else lit A (z e).1 + lit A (z e).2
def hits (A s : Finset V) := ∑ x ∈ s, lit A x

theorem count_nodes (h : Build z s l g) : s.card = g+l.length := by
  induction h with
  | empty => simp
  | root _ n ih => rw [Finset.card_insert_of_not_mem n,ih]; omega
  | link _ _ _ n ih => rw [Finset.card_insert_of_not_mem n,ih,List.length_cons]; omega
  | perm _ q ih => rw [ih,q.length_eq]

theorem handshake (A : Finset V) (h : Build z s l g) :
    sumL l (rate z A) + ∑ x ∈ s \ A, sumL l (deg z x) = 2*l.length := by
  have ends := ends_mem h
  clear h
  induction l with
  | nil => simp
  | cons e l ih =>
    have q := ih (fun f hf => ends f (by simp [hf]))
    obtain ⟨x,y,ne⟩ := ends e (by simp)
    have step : rate z A e + ∑ i ∈ s \ A, deg z i e = 2 := by
      unfold rate deg mark lit
      rw [Finset.sum_add_distrib]
      by_cases a : (z e).1 ∈ A <;> by_cases b : (z e).2 ∈ A <;>
        norm_num [ne,x,y,a,b]
    simp only [sum_cons,Finset.sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [step,q]

theorem upper (h : Build z s l g) (t : tidy z A s l) :
    sumL l (rate z A) ≤ 2*(hits A s-g) := by
  have a : 2*((s \ A).card:ℝ) ≤ ∑ x ∈ s \ A, sumL l (deg z x) := by
    simpa [mul_comm] using Finset.sum_le_sum (s := s \ A)
      (fun i hi => t i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  have b : hits A s + ((s \ A).card:ℝ) = s.card := by
    have u : (∑ x ∈ s \ A, (1-lit A x)) = ((s \ A).card:ℝ) := by
      convert Finset.sum_congr (s₁ := s \ A) (s₂ := s \ A) rfl
        (f := fun x => 1-lit A x) (g := fun _ => (1:ℝ)) (fun x hx => by
          simp [lit,(Finset.mem_sdiff.mp hx).2]) using 1
      simp
    have d : (∑ x ∈ s \ A, (1-lit A x)) = ∑ x ∈ s, (1-lit A x) := by
      apply Finset.sum_subset Finset.sdiff_subset
      intro x hx hn
      have m : x ∈ A := by by_contra p; exact hn (Finset.mem_sdiff.mpr ⟨hx,p⟩)
      simp [lit,m]
    rw [← u,d,Finset.sum_sub_distrib]
    simp [hits]
  rw [count_nodes h,Nat.cast_add] at b
  linarith only [a,b,handshake A h]

theorem rate_pos (z : Ends E V) (A : Finset V) (e : E) : 0 ≤ rate z A e := by
  unfold rate lit; split_ifs <;> norm_num

theorem lower (A : Finset V) (h : Cover z s l g) :
    hits A s ≤ g + sumL l (rate z A) := by
  induction h with
  | empty => simp [hits]
  | @root s l r x _ ih =>
    by_cases n : x ∈ s
    · rw [Finset.insert_eq_of_mem n]; push_cast; linarith
    have p : lit A x ≤ 1 := by unfold lit; split <;> norm_num
    unfold hits at *
    rw [Finset.sum_insert n]; push_cast; linarith
  | @link s l r e x y _ a hx ih =>
    rw [sum_cons]
    by_cases n : y ∈ s
    · rw [Finset.insert_eq_of_mem n]; linarith [rate_pos z A e]
    have ne : x ≠ y := by rintro rfl; contradiction
    have q : 0 ≤ lit A x := by unfold lit; split <;> norm_num
    have p : lit A y ≤ rate z A e := by
      rcases a with a|a <;> simp [rate,a,ne,ne.symm,q]
    unfold hits at *
    rw [Finset.sum_insert n]; linarith

variable [Fintype V]
def loss (p : V → ℝ) (s : Finset V) := ∑ x ∈ Finset.univ \ s, p x
def sub (w r : E → ℝ) (d : ℝ) := fun x => w x - d*r x

theorem loss_sub (p : V → ℝ) (A s : Finset V) (d : ℝ) :
    loss (sub p (lit A) d) s = loss p s - d*(hits A Finset.univ - hits A s) := by
  have q := Finset.sum_sdiff (f := lit A) (Finset.subset_univ s)
  unfold loss sub hits
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← q,add_sub_cancel_right]

theorem edge_sub (w r : E → ℝ) (d : ℝ) (l : List E) :
    sumL l (sub w r d) = sumL l w - d * sumL l r := by
  induction l with
  | nil => simp
  | cons e l ih => rw [sum_cons,ih,sum_cons,sum_cons]; unfold sub; ring

def Wins (z : Ends E V) (g : ℕ) (p : V → ℝ) (w : E → ℝ) (s : Finset V) (l : List E) :=
  ∀ t m r, Cover z t m r → r ≤ g →
    sumL l w + 2*loss p s ≤ 2*sumL m w + 2*loss p t

theorem lift_time {p : V → ℝ} {w : E → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : Build z s l g) (pr : tidy z A s l)
    (win : Wins z g (sub p (lit A) d) (sub w (rate z A) d) s l) :
    Wins z g p w s l := by
  intro t m r comp le
  specialize win t m r comp le
  rw [edge_sub,edge_sub,loss_sub,loss_sub] at win
  have low : hits A t ≤ (g:ℝ) + sumL m (rate z A) :=
    le_trans (lower A comp) (add_le_add_right (by exact_mod_cast le) _)
  linarith only [win,mul_le_mul_of_nonneg_left low hd,mul_le_mul_of_nonneg_left (upper h pr) hd]

end
end Papers.Graph.Growth
