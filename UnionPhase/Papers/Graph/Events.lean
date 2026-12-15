import Papers.Core
namespace Papers.Graph
noncomputable section

/-- Time in ticks after doubling integral costs and prizes. A clock stores
the last time its cluster was active and the total accumulated growth. -/
def Tick (x : ℝ) : Prop := ∃ k : ℤ, x = k
def EvenTick (x : ℝ) : Prop := ∃ k : ℤ, x = 2*(k:ℝ)
def Clock (t x : ℝ) : Prop := Tick t ∧ EvenTick (t-x)

theorem startClock : Clock 0 0 := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

theorem advanceClock {t x u : ℝ} (h : Clock t x) (hu : Tick u) :
    Clock u (x+(u-t)) := by
  refine ⟨hu,?_⟩
  rw [show u-(x+(u-t)) = t-x by ring]
  exact h.2

theorem clockValue {t x : ℝ} (h : Clock t x) : Tick x := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  exact ⟨i-2*j, by push_cast; linarith⟩

theorem deactivate {p : ℝ} {ι : Type} (S : Finset ι) (y : ι → ℝ)
    (hp : Tick p) (hy : ∀ i ∈ S, Tick (y i)) : Tick (p-∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S fresh ih =>
    obtain ⟨k,hk⟩ := ih (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    obtain ⟨a,ha⟩ := hy i (Finset.mem_insert_self _ _)
    exact ⟨k-a,by rw [Finset.sum_insert fresh]; push_cast; linarith⟩

/-- Active-active and active-inactive merge times, respectively. -/
theorem activeMerge {c t x y : ℝ} (hc : EvenTick c) (hx : Clock t x) (hy : Clock t y) :
    Tick (t+(c-x-y)/2) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hx.2
  obtain ⟨d,hd⟩ := hy.2
  exact ⟨a+b+d,by push_cast; linarith⟩

theorem dormantMerge {c t x u y : ℝ} (hc : EvenTick c) (hx : Clock t x) (hy : Clock u y) :
    Tick (t+(c-x-y)) ∧ EvenTick (t+(c-x-y)-u) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hx.2
  obtain ⟨⟨d,hd⟩,f,hf⟩ := hy
  exact ⟨⟨2*(a+b+f)-d,by push_cast; linarith⟩,⟨a+b+f-d,by push_cast; linarith⟩⟩

theorem reactivate {u v z : ℝ} (h : Clock u z) (e : EvenTick (v-u)) : Clock v z := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := h
  obtain ⟨c,hc⟩ := e
  exact ⟨⟨a+2*c,by push_cast; linarith⟩,⟨b+c,by push_cast; linarith⟩⟩

/-- A finite expression for event times, with past clock values certified
at the stage where they are used. -/
inductive Deadline : ℝ → Prop
  | edge {c t x y} : EvenTick c → Clock t x → Clock t y → Deadline (t+(c-x-y)/2)
  | wake {c t x u y} : EvenTick c → Clock t x → Clock u y → Deadline (t+(c-x-y))
  | stop {p t paid} : Tick p → Tick t → Tick paid → Deadline (t+(p-paid))

theorem theorem26 {d : ℝ} (e : Deadline d) : Tick d := by
  cases e with
  | edge c x y => exact activeMerge c x y
  | wake c x y => exact (dormantMerge c x y).1
  | stop p t paid =>
    obtain ⟨a,ha⟩ := p
    obtain ⟨b,hb⟩ := t
    obtain ⟨i,hi⟩ := paid
    exact ⟨b+(a-i),by push_cast; linarith⟩

theorem separation {a b : ℝ} (ha : Deadline a) (hb : Deadline b) (h : a < b) :
    a+1 ≤ b := by
  obtain ⟨i,rfl⟩ := theorem26 ha
  obtain ⟨j,rfl⟩ := theorem26 hb
  have hh : i < j := by exact_mod_cast h
  exact_mod_cast (show i+1 ≤ j by omega)

/-- Integer implementation. Give both endpoints a notification after ceil(r/2)
more active ticks, including a currently dormant endpoint. These are wake-up
thresholds, independent of the constraint's true slack. -/
def alarm (r : ℕ) := (r+1)/2

theorem noMiss {r x y : ℕ} (hx : x < alarm r) (hy : y < alarm r) : x+y < r := by
  unfold alarm at *; omega

/-- If both endpoints grow for the next tick, parity rules out a
one-tick residual and thus prevents the two moats crossing. -/
theorem noCross {r x y : ℕ} (hx : x < alarm r) (hy : y < alarm r)
    (even : (r-x-y)%2 = 0) : x+y+2 ≤ r := by
  have h := noMiss hx hy
  omega

theorem activeParity {r : ℕ} {t x y c : ℝ} (hx : Clock t x) (hy : Clock t y)
    (hc : EvenTick c) (slack : (r:ℝ) = c-x-y) : r%2 = 0 := by
  obtain ⟨a,ha⟩ := activeMerge hc hx hy
  obtain ⟨b,hb⟩ := hx.1
  have h : (r:ℝ) = 2*((a-b:ℤ):ℝ) := by push_cast; linarith
  have hh : (r:ℤ) = 2*(a-b) := by exact_mod_cast h
  omega

/-- Each notification is specified by the actual growth of the two
endpoints since the last reset. The last pair may have become internal. -/
inductive Alarms : ℕ → ℕ → Prop
  | done {r} : Alarms r 0
  | fire {r x y n} : 0 < r → x+y ≤ r → (x = alarm r ∨ y = alarm r) →
      Alarms (r-x-y) n → Alarms r (n+1)

theorem perEdge {r n : ℕ} (a : Alarms r n) (bits : ℕ) (cap : r < 2^bits) : n ≤ bits := by
  induction a generalizing bits with
  | done => omega
  | @fire r x y n pos ok hit _ ih =>
    cases bits with
    | zero => simp at cap; omega
    | succ bits =>
      rw [pow_succ] at cap
      unfold alarm at hit
      exact Nat.succ_le_succ (ih bits (by omega))

/-- Original two-event charging argument, with its progress condition
explicit. A run of consecutive uncharged events is not allowed. -/
inductive Charges : ℕ → ℕ → Prop
  | done {r n} : n ≤ 1 → Charges r n
  | pair {r s n} : 0 < r → 2*s ≤ r → Charges s n → Charges r (n+2)

theorem pairCount {r n : ℕ} (a : Charges r n) (bits : ℕ) (cap : r < 2^bits) :
    n ≤ 2*bits+1 := by
  induction a generalizing bits with
  | done h => omega
  | pair pos prog _ ih =>
    cases bits with
    | zero => simp at cap; omega
    | succ bits =>
      rw [pow_succ] at cap
      have h := ih bits (by omega)
      omega

theorem corollary27 {ι : Type} (edges : Finset ι) (r n : ι → ℕ) (bits : ℕ)
    (runs : ∀ i ∈ edges, Alarms (r i) (n i)) (cap : ∀ i ∈ edges, r i < 2^bits) :
    ∑ i ∈ edges, n i ≤ edges.card * bits := by
  simpa using Finset.sum_le_sum (s := edges) (fun i hi => perEdge (runs i hi) bits (cap i hi))
end
end Papers.Graph
