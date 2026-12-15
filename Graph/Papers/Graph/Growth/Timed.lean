import Papers.Graph.Growth.Grid
namespace Papers.Graph.Growth
open Schedule
noncomputable section
variable {V : Type} [DecidableEq V] {m : ℕ} {z : Ends (Fin m) V} {A U : Finset V}
  {p : V → ℝ} {w : Fin m → ℝ} {τ D : ℝ} {s t : State m} {d j g n : ℕ}
  {l : List (Fin m)}

/-- Drain simultaneous alarms before changing the active set. A tight
constraint becomes a zero cache with alarms on both sides. -/
def clean (s : State m) := ∀ i, due (s i) → (s i).start = 0
inductive Drain (m : ℕ) : State m → State m → ℕ → Prop
  | done {s} : clean s → Drain m s s 0
  | next {s t j} (i : Fin m) : 0 < (s i).start → due (s i) →
      Drain m (resetAt s i) t j → Drain m s t (j+1)

theorem drain_exists (s : State m) : ∃ t j, Drain m s t j := by
  classical
  induction hn : power s using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases a : clean s
    · exact ⟨s,0,.done a⟩
    unfold clean at a
    push_neg at a
    obtain ⟨i,b,c⟩ := a
    have pos := Nat.pos_of_ne_zero c
    have dec : power (resetAt s i) < n := hn ▸ change s i pos b
    obtain ⟨t,j,q⟩ := ih _ dec (resetAt s i) rfl
    exact ⟨_,_,.next i pos b q⟩

omit [DecidableEq V] in
theorem drain_sync (r : Drain m s t j) (h : Sync τ z p w A s) :
    Sync τ z p w A t ∧ clean t := by
  induction r with
  | done a => exact ⟨h,a⟩
  | next i _ _ _ ih =>
    have q := reset_spec h.good i
    obtain ⟨lag,onA,hq⟩ := h.parity
    exact ih ⟨h.unit,fun k => (q k).1,fun k => by rw [(q k).2]; exact h.price k,
      h.prize,lag,onA,fun k ne => by rw [(q k).2]; exact hq k ne⟩

omit [DecidableEq V] in
theorem discover (h : Sync τ z p w A s) (ready : clean s) {e : Fin m} (zero : w e = 0) :
    (s e).x = alarm (s e).start ∧ (s e).y = alarm (s e).start := by
  rw [h.price] at zero
  have r : Schedule.residual (s e) = 0 := by
    exact_mod_cast (mul_eq_zero.mp zero).resolve_right h.unit.ne'
  have v := h.good e
  have dueNow : due (s e) := by
    unfold valid alarm at v
    unfold Schedule.residual at r
    unfold due alarm; omega
  have q := ready e dueNow
  unfold valid alarm at v
  unfold alarm; omega

structure Phase (τ : ℝ) (z : Ends (Fin m) V) (A : Finset V) (s : State m) (D : ℝ)
    (t : State m) (j : ℕ) : Prop where
  ready : clean s
  events : ∃ d : ℕ, ∃ b k r, D = d*τ ∧ Segment (left z A) (right z A) s d b k ∧
    Drain m b t r ∧ j = k+r

theorem schedule (h : Sync τ z p w A s) (cs : clean s) (a : Jump z p w A D)
    (hit : Event z p w A D) :
    ∃ t j, Phase τ z A s D t j ∧ clean t ∧
      Sync τ z (sub p (lit A) D) (sub w (rate z A) D) A t := by
  obtain ⟨d,rfl⟩ := grid_event h hit
  obtain ⟨b,k,q⟩ := simulate h.good (binary z A) (safe_jump h a)
  obtain ⟨t,r,dr⟩ := drain_exists b
  obtain ⟨h',c⟩ := drain_sync dr (moved h a q)
  exact ⟨t,k+r,⟨cs,d,b,k,r,rfl,q,dr,rfl⟩,c,h'⟩

/-- The same selected edges and pruned output as a structural run,
with explicit endpoint alarm operations interleaved. -/
inductive Timed (τ : ℝ) (g : ℕ) : Ends (Fin m) V → (V → ℝ) → (Fin m → ℝ) →
    Finset V → Finset V → List (Fin m) → State m → ℕ → Prop
  | stop {z p w} {A : Finset V} {s} : A.card = g → Timed τ g z p w A A [] s 0
  | drop {z p w} {A : Finset V} {D x U l s t j n} : g < A.card → Jump z p w A D →
      Phase τ z A s D t j → x ∈ A → sub p (lit A) D x = 0 →
      Timed τ g z (sub p (lit A) D) (sub w (rate z A) D) (A.erase x) U l t n →
      Timed τ g z p w A U l s (j+n+1)
  | join {z p w} {A : Finset V} {D x y e U l s t j n} : g < A.card → Jump z p w A D →
      Phase τ z A s D t j → x ∈ A → x ≠ y → Arc z e x y →
      sub w (rate z A) D e = 0 → (t e).x = alarm (t e).start → (t e).y = alarm (t e).start →
      Timed τ g (fuse z x y) (pool (sub p (lit A) D) x y) (sub w (rate z A) D)
        (A.erase y) U l t n →
      Timed τ g z p w A (unwind z A x y e U l).1 (unwind z A x y e U l).2 s (j+n+1)

theorem refine_run (h : Run g z p w A U l n) (syn : Sync τ z p w A s) (cs : clean s) :
    ∃ j, Timed τ g z p w A U l s j := by
  induction h generalizing s with
  | stop eq => exact ⟨_,.stop eq⟩
  | drop more jump hx eq _ ih =>
    obtain ⟨t,j,ph,ct,q⟩ := schedule syn cs jump (.inl ⟨_,hx,eq⟩)
    obtain ⟨n,r⟩ := ih (sync_drop q _) ct
    exact ⟨_,.drop more jump ph hx eq r⟩
  | join more jump hx ne a eq _ ih =>
    obtain ⟨t,j,ph,ct,q⟩ := schedule syn cs jump (.inr ⟨_,_,_,hx,ne,a,eq⟩)
    obtain ⟨leftD,rightD⟩ := discover q ct eq
    obtain ⟨n,r⟩ := ih (sync_join q hx ne a eq) ct
    exact ⟨_,.join more jump ph hx ne a eq leftD rightD r⟩

theorem erase_alarms (h : Timed τ g z p w A U l s j) :
    ∃ n, Run g z p w A U l n := by
  induction h with
  | stop eq => exact ⟨_,.stop eq⟩
  | drop more jump _ hx eq _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_,.drop more jump hx eq r⟩
  | join more jump _ hx ne a eq _ _ _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_,.join more jump hx ne a eq r⟩

end
end Papers.Graph.Growth
