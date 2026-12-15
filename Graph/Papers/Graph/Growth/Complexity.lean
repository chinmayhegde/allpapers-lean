import Papers.Graph.Growth.Timed
import Papers.Graph.Growth.Recovery
namespace Papers.Graph.Growth
open Schedule
noncomputable section
variable {V : Type} [DecidableEq V] {m : ℕ} {z : Ends (Fin m) V} {A U R : Finset V}
  {p : V → ℝ} {w : Fin m → ℝ} {τ D : ℝ} {s t : State m} {d j g n r a b : ℕ}
  {l : List (Fin m)} {x y : Speed m}

theorem segment_trace (seg : Segment x y s d t j) (h : Trace m t r a b n) :
    Trace m s r a b (j+n) := by
  induction seg with
  | @last s d _ =>
    rw [zero_add]
    exact .jump (t := slide s x y d) (fun _ => rfl) h
  | @more s d k i t j lt fit hit pos _ ih =>
    have q : 0 < (slide s x y k i).start := by unfold Schedule.residual at pos; omega
    rw [show j+1+n = j+n+1 by omega]
    exact .jump (t := slide s x y k) (fun _ => rfl)
      (.notify i q (hit.imp And.left And.left) (ih h))

theorem drain_trace (dr : Drain m s t j) (h : Trace m t r a b n) :
    Trace m s r a b (j+n) := by
  induction dr with
  | done => simpa
  | @next s t j i pos hit _ ih =>
    rw [show j+1+n = j+n+1 by omega]
    exact .notify i pos hit (ih h)

theorem phase_trace (ph : Phase τ z A s D t j) (h : Trace m t r a b n) :
    Trace m s r a b (j+n) := by
  obtain ⟨_,_,_,_,_,seg,dr,rfl⟩ := ph.events
  rw [add_assoc]
  exact segment_trace seg (drain_trace dr h)

theorem extract (run : Timed τ g z p w A U l s j) (bound : Within z R) (subR : A ⊆ R) :
    Trace m s R.card A.card (2*m) j := by
  induction run generalizing R with
  | stop => exact .stop _ _ _ _
  | @drop z p w A D x U l s t j n _ _ ph hx _ _ ih =>
    have q := Trace.deactivate (ih bound ((Finset.erase_subset _ _).trans subR))
    rw [Finset.card_erase_add_one hx] at q
    rw [add_assoc]
    exact phase_trace ph q
  | @join z p w A D x y e U l s t j n _ _ ph hx ne edge _ _ _ _ ih =>
    have hy : y ∈ R := by
      have t := bound e
      rcases edge with q|q <;> rw [q] at t
      · exact t.2
      exact t.1
    have q := ih (fewer bound ne (subR hx)) (Finset.erase_subset_erase y subR)
    rw [add_assoc]
    apply phase_trace ph
    by_cases h : y ∈ A
    · have u := Trace.both q
      rw [Finset.card_erase_add_one hy,Finset.card_erase_add_one h] at u
      exact u
    have u := Trace.wake q
    rw [Finset.card_erase_add_one hy,Finset.erase_eq_of_not_mem h] at u
    exact u

variable [Fintype V] {bits : ℕ} {cost : Fin m → ℕ}

def start (cost : Fin m → ℕ) : State m := fun e => fresh (cost e)

structure Grid (τ : ℝ) (p : V → ℝ) (w : Fin m → ℝ) (cost : Fin m → ℕ) : Prop where
  positive : 0 < τ
  nodes : ∀ v, tick τ (p v)
  edges : ∀ e, w e = cost e * τ
  even : ∀ e, cost e % 2 = 0

omit [DecidableEq V] [Fintype V] in
theorem initial (z : Ends (Fin m) V) (grid : Grid τ p w cost) (A : Finset V) :
    Sync τ z p w A (start cost) ∧ clean (start cost) := by
  refine ⟨⟨grid.positive,fun _ => reset_valid _,fun i => ?_,grid.nodes,
    fun _ => 0,fun _ _ => rfl,fun i _ => ?_⟩,fun i hit => ?_⟩
  · simpa [start,Schedule.residual,fresh] using grid.edges i
  · simpa [start,Schedule.residual,fresh] using grid.even i
  simp only [due,start,fresh,alarm] at hit ⊢
  omega

theorem accounting (r : Timed τ g z p w Finset.univ U l (start cost) j) :
    Trace m (start cost) (Fintype.card V) (Fintype.card V) (2*m) j := by
  simpa using extract r (R := Finset.univ)
    (fun _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩) (Finset.Subset.refl _)

/-- Repaired Corollary 27 including structural events and tied
notifications. This bound is derived from a growth run, with no trace
or charging condition on the input. -/
theorem repaired27 (h : Run g z p w Finset.univ U l n)
    (grid : Grid τ p w cost) (cap : ∀ e, cost e < 2^bits) :
    ∃ j, Timed τ g z p w Finset.univ U l (start cost) j ∧
      j ≤ 2*Fintype.card V+(bits+2)*m := by
  obtain ⟨syn,cs⟩ := initial z grid Finset.univ
  obtain ⟨j,r⟩ := refine_run h syn cs
  exact ⟨j,r,global_bound cost cap (accounting r)⟩

/-- Simultaneous existence, end-to-end approximation and event count. -/
theorem repaired (z : Ends (Fin m) V) (g : ℕ) (grid : Grid τ p w cost)
    (cap : ∀ e, cost e < 2^bits) :
    ∃ U l j, Timed τ (rootsNeeded V g) z p w Finset.univ U l (start cost) j ∧
      j ≤ 2*Fintype.card V+(bits+2)*m ∧
      Spans (network z w) U (rootsNeeded V g) l.length (sumL l w) ∧
      ∀ f : Forest (network z w) g, sumL l w + 2*loss p U ≤ 2*f.weight + 2*loss p f.vertices := by
  have hp (v) : 0 ≤ p v := by
    obtain ⟨d,eq⟩ := grid.nodes v
    rw [eq]; exact mul_nonneg (by positivity) grid.positive.le
  have hw (e) : 0 ≤ w e := by
    rw [grid.edges]; exact mul_nonneg (by positivity) grid.positive.le
  obtain ⟨U,l,n,h,_,_⟩ := solve z hp hw (show rootsNeeded V g ≤ Fintype.card V from min_le_right _ _)
  obtain ⟨j,r,b⟩ := repaired27 h grid cap
  exact ⟨U,l,j,r,b,theorem5 hw hp h⟩

open Runtime
/-- Runtime in a word model charging a logarithmic price per event
and a setup and cleanup pass. -/
theorem repaired28 (h : Timed τ g z p w Finset.univ U l (start cost) j)
    (cap : ∀ e, cost e < 2^(b*levels (Fintype.card V))) (hd : Fintype.card V ≤ 2*m)
    (C : ℕ) :
    2*((Fintype.card V+m)*C*levels (Fintype.card V)) + j*(C*levels (Fintype.card V)) ≤
      (12+b)*m*C*(levels (Fintype.card V))^2 := by
  let L := levels (Fintype.card V)
  let init := (Fintype.card V+m)*C*L
  let u : Invocation (Fintype.card V) m C b :=
    ⟨cost,cap,j,accounting h,init,init,fun _ => C*L,le_rfl,le_rfl,fun _ => le_rfl⟩
  simpa [work,u,init,L,two_mul] using invocation u hd

end
end Papers.Graph.Growth
