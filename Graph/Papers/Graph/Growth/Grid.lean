import Papers.Graph.Growth.Playback
import Papers.Graph.Growth.Progress
namespace Papers.Graph.Growth
noncomputable section
open Schedule
variable {V : Type} [DecidableEq V] {m : ℕ} {z : Ends (Fin m) V} {A : Finset V}
  {p : V → ℝ} {w : Fin m → ℝ} {τ D : ℝ} {s t : State m} {d j : ℕ}

def moving (A : Finset V) (x y : V) : ℕ := if x ≠ y ∧ x ∈ A then 1 else 0
def left (z : Ends (Fin m) V) (A : Finset V) (e : Fin m) := moving A (z e).1 (z e).2
def right (z : Ends (Fin m) V) (A : Finset V) (e : Fin m) := moving A (z e).2 (z e).1

theorem binary (z : Ends (Fin m) V) (A : Finset V) (e : Fin m) :
    left z A e ≤ 1 ∧ right z A e ≤ 1 := by unfold left right moving; split_ifs <;> simp

theorem speeds (z : Ends (Fin m) V) (A : Finset V) (e : Fin m) :
    rate z A e = (left z A e : ℝ) + right z A e := by
  by_cases eq : (z e).1 = (z e).2
  · simp [rate,left,right,moving,eq]
  simp [rate,left,right,moving,lit,eq,Ne.symm eq]

def tick (τ p : ℝ) := ∃ n : ℕ, p = n * τ

/-- The parity of a crossing slack is the sum of two local clock
offsets. A live endpoint has zero offset. -/
structure Sync (τ : ℝ) (z : Ends (Fin m) V) (p : V → ℝ) (w : Fin m → ℝ)
    (A : Finset V) (s : State m) : Prop where
  unit : 0 < τ
  good : ∀ i, valid (s i)
  price : ∀ i, w i = Schedule.residual (s i) * τ
  prize : ∀ x, tick τ (p x)
  parity : ∃ lag : V → ℕ, (∀ x ∈ A, lag x = 0) ∧
    ∀ i, (z i).1 ≠ (z i).2 →
      (Schedule.residual (s i) + lag (z i).1 + lag (z i).2)%2 = 0

theorem grid_event (h : Sync τ z p w A s) (hit : Event z p w A D) : tick τ D := by
  rcases hit with ⟨x,hx,eq⟩|⟨e,x,y,hx,ne,a,eq⟩
  · simpa [sub,lit,hx] using (show tick τ D from by
      have t : p x = D := by simpa [sub,lit,hx,sub_eq_zero] using eq
      rw [← t]; exact h.prize x)
  have r : rate z A e = 1 + lit A y := by
    rcases a with a|a <;> simp [rate,a,ne,ne.symm,lit,hx,add_comm]
  rw [sub,r,h.price] at eq
  by_cases hy : y ∈ A
  · obtain ⟨lag,live,q⟩ := h.parity
    have even : Schedule.residual (s e) % 2 = 0 := by
      have hq := q e (by rcases a with a|a <;> simp [a,ne,ne.symm])
      rcases a with a|a <;> simpa [a,live x hx,live y hy] using hq
    let n := Schedule.residual (s e)/2
    have count : Schedule.residual (s e) = 2*n := by unfold n; omega
    rw [count] at eq
    simp only [lit,hy,ite_true,Nat.cast_mul,Nat.cast_ofNat] at eq
    exact ⟨n,by linarith⟩
  exact ⟨Schedule.residual (s e),by simp [lit,hy] at eq; linarith⟩

theorem safe_jump (h : Sync τ z p w A s) (a : Jump z p w A (d*τ)) :
    safe s (left z A) (right z A) d := by
  intro i
  have q := a.2.cost i
  rw [sub,h.price,speeds] at q
  have le : ((d*left z A i + d*right z A i : ℕ):ℝ)*τ ≤ Schedule.residual (s i)*τ := by
    push_cast; linarith
  exact_mod_cast (le_of_mul_le_mul_right le h.unit)

theorem moved (h : Sync τ z p w A s) (a : Jump z p w A (d*τ))
    (seg : Segment (left z A) (right z A) s d t j) :
    Sync τ z (sub p (lit A) (d*τ)) (sub w (rate z A) (d*τ)) A t := by
  obtain ⟨v,eq,_⟩ := playback seg h.good (safe_jump h a)
  refine ⟨h.unit,v,fun i => ?_,fun x => ?_,?_⟩
  · rw [sub,h.price,← eq i,speeds]; push_cast; ring
  · obtain ⟨n,hn⟩ := h.prize x
    by_cases hx : x ∈ A
    · have q := a.2.pos x
      simp only [sub,lit,hx,ite_true,mul_one,hn] at q
      have le : d ≤ n := by exact_mod_cast le_of_mul_le_mul_right (sub_nonneg.mp q) h.unit
      exact ⟨n-d,by simp [sub,lit,hx,hn,Nat.cast_sub le,sub_mul]⟩
    exact ⟨n,by simp [sub,lit,hx,hn]⟩
  obtain ⟨lag,onA,even⟩ := h.parity
  refine ⟨fun x => if x ∈ A then 0 else lag x + d,fun x hx => by simp [hx],?_⟩
  intro e ne
  have q := even e ne
  have r := eq e
  by_cases hx : (z e).1 ∈ A <;> by_cases hy : (z e).2 ∈ A <;>
    simp [left,right,moving,ne,ne.symm,hx,hy,onA] at q r ⊢ <;> omega

theorem sync_drop (h : Sync τ z p w A s) (x : V) : Sync τ z p w (A.erase x) s := by
  obtain ⟨lag,onA,q⟩ := h.parity
  exact ⟨h.unit,h.good,h.price,h.prize,lag,fun y hy => onA _ (Finset.mem_erase.mp hy).2,q⟩

theorem sync_join (h : Sync τ z p w A s) {x y : V} {e : Fin m} (hx : x ∈ A)
    (ne : x ≠ y) (a : Arc z e x y) (zero : w e = 0) :
    Sync τ (fuse z x y) (pool p x y) w (A.erase y) s := by
  obtain ⟨lag,onA,q⟩ := h.parity
  refine ⟨h.unit,h.good,h.price,fun v => ?_,lag,
    fun v hv => onA v (Finset.mem_erase.mp hv).2,?_⟩
  · obtain ⟨k,hk⟩ := h.prize v
    obtain ⟨l,hl⟩ := h.prize y
    by_cases eq : v = y
    · exact ⟨0,by simp [pool,eq,ne.symm]⟩
    by_cases eq' : v = x
    · exact ⟨k+l,by rw [pool,if_pos eq',if_neg eq,hk,hl]; push_cast; ring⟩
    exact ⟨k,by simp [pool,eq,eq',hk]⟩
  have ze : Schedule.residual (s e) = 0 := by
    rw [h.price] at zero
    exact_mod_cast (mul_eq_zero.mp zero).resolve_right h.unit.ne'
  have even : lag y % 2 = 0 := by
    have t := q e (by rcases a with a|a <;> simp [a,ne,ne.symm])
    rcases a with a|a <;> simpa [a,ze,onA x hx] using t
  intro i hi
  have r := q i (by intro eq; simp [fuse,eq] at hi)
  by_cases h1 : (z i).1 = y <;> by_cases h2 : (z i).2 = y <;>
    simp [fuse,bucket,h1,h2,onA x hx] at r ⊢ <;> omega

end
end Papers.Graph.Growth
