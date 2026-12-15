import Papers.Graph.Runtime
namespace Papers.Graph.Schedule

/-- Local cache at the last notification and growth since that notification. -/
structure Cache where
  start : ℕ
  x : ℕ
  y : ℕ

def residual (a : Cache) := a.start - a.x - a.y
def due (a : Cache) := a.x = alarm a.start ∨ a.y = alarm a.start
def valid (a : Cache) := a.x ≤ alarm a.start ∧ a.y ≤ alarm a.start ∧ a.x+a.y ≤ a.start
def fresh (r : ℕ) : Cache := ⟨r,0,0⟩
def advance (a : Cache) (u v : ℕ) : Cache := ⟨a.start,a.x+u,a.y+v⟩

theorem reset_valid (r : ℕ) : valid (fresh r) := by simp [valid,fresh]

/-- The queue must jump no farther than either scheduled alarm.
u and v are zero on sleeping sides, identical positive jumps on active
sides. Only the latter case needs parity. -/
theorem advance_valid (a : Cache) (h : valid a) (u v : ℕ)
    (hu : a.x+u ≤ alarm a.start) (hv : a.y+v ≤ alarm a.start)
    (ready : 0 < u+v → ¬due a)
    (both : 0 < u → 0 < v → u = v ∧ (residual a)%2 = 0) :
    valid (advance a u v) ∧
    residual (advance a u v) + u + v = residual a ∧
    (residual (advance a u v) = 0 → due (advance a u v)) := by
  have safe : a.x+u+(a.y+v) ≤ a.start := by
    unfold valid at h
    unfold due alarm at ready
    unfold residual at both
    unfold alarm at *
    by_cases pos : 0 < u+v
    · specialize ready pos
      by_cases left : 0 < u
      · by_cases right : 0 < v
        · obtain ⟨same,parity⟩ := both left right
          omega
        omega
      omega
    omega
  refine ⟨⟨hu,hv,safe⟩,?_,?_⟩
  · simp only [residual,advance]; omega
  intro tight
  simp only [residual,advance] at tight
  simp only [due,advance]
  by_contra miss
  have parts := not_or.mp miss
  have := noMiss (lt_of_le_of_ne hu parts.1) (lt_of_le_of_ne hv parts.2)
  omega

def credits (r : ℕ) := if r = 0 then 0 else r.log2+1

theorem bit_cap {r bits : ℕ} (b : r < 2^bits) : credits r ≤ bits := by
  unfold credits
  split
  next => omega
  next h =>
    by_contra! bad
    have a := (Nat.le_log2 h).mp (show bits ≤ r.log2 by omega)
    omega

theorem fire_decreases (a : Cache) (pos : 0 < a.start) (h : due a) :
    credits (residual a) + 1 ≤ credits a.start := by
  have half : 2*residual a ≤ a.start := by
    unfold due alarm at h
    unfold residual; omega
  have hx := Nat.lt_log2_self (n := a.start)
  rw [pow_succ] at hx
  have s := bit_cap (show residual a < 2^a.start.log2 by omega)
  rw [show credits a.start = a.start.log2+1 by simp [credits,pos.ne']]
  omega

variable {m : ℕ}
abbrev State (m : ℕ) := Fin m → Cache

def power (s : State m) := ∑ i, credits (s i).start

theorem change (s : State m) (i : Fin m) (h : 0 < (s i).start) (hit : due (s i)) :
    power (Function.update s i (fresh (residual (s i)))) + 1 ≤ power s := by
  unfold power
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => credits (s j).start) (Finset.mem_univ i)]
  have same : ∑ j ∈ Finset.univ.erase i, credits
      ((Function.update s i (fresh (residual (s i)))) j).start =
      ∑ j ∈ Finset.univ.erase i, credits (s j).start := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [same,Function.update_self]
  simp only [fresh]
  have := fire_decreases (s i) h hit
  omega

/-- One event extraction per transition. Any amount of valid clock
advance can precede an extraction. A tight edge whose reset slack is
zero can be paid for by the structural merge itself. Each physical
edge has two slots for internal entries that become obsolete. -/
inductive Trace (m : ℕ) : State m → ℕ → ℕ → ℕ → ℕ → Prop
  | stop (s r a slots) : Trace m s r a slots 0
  | jump {s t : State m} {r a slots n} :
      (∀ i, (t i).start = (s i).start) →
      Trace m t r a slots n → Trace m s r a slots n
  | notify {s : State m} {r a slots n} (i : Fin m) :
      0 < (s i).start → due (s i) →
      Trace m (Function.update s i (fresh (residual (s i)))) r a slots n →
      Trace m s r a slots (n+1)
  | deactivate {s r a slots n} : Trace m s r a slots n → Trace m s r (a+1) slots (n+1)
  | both {s r a slots n} : Trace m s r a slots n → Trace m s (r+1) (a+1) slots (n+1)
  | wake {s r a slots n} : Trace m s r a slots n → Trace m s (r+1) a slots (n+1)
  | obsolete {s r a slots n} : Trace m s r a slots n → Trace m s r a (slots+1) (n+1)

theorem amortized {s : State m} {r a slots n} (h : Trace m s r a slots n) :
    n ≤ power s + r + a + slots := by
  induction h with
  | stop => omega
  | @jump s t _ _ _ _ same _ ih =>
    have eq : power t = power s := Finset.sum_congr rfl (fun i _ => by rw [same])
    omega
  | notify i pos hit _ ih =>
    have := change _ i pos hit
    omega
  | deactivate _ ih | both _ ih | wake _ ih | obsolete _ ih => omega

theorem global_bound {d bits n : ℕ} (cost : Fin m → ℕ) (cap : ∀ i, cost i < 2^bits)
    (h : Trace m (fun i => fresh (cost i)) d d (2*m) n) : n ≤ 2*d+(bits+2)*m := by
  have start : power (fun i => fresh (cost i)) ≤ m*bits := by
    simpa [power,fresh] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => bit_cap (cap i))
  have t := amortized h
  rw [add_mul,Nat.mul_comm bits]; omega

open Papers.Graph.Runtime

/-- Cost model in word operations. An invocation includes initialization,
event work, and a final scan. The bit count is for scaled input ticks. -/
structure Invocation (d m C b : ℕ) where
  cost : Fin m → ℕ
  cap : ∀ i, cost i < 2^(b*levels d)
  n : ℕ
  schedule : Trace m (fun i => fresh (cost i)) d d (2*m) n
  setup : ℕ
  cleanup : ℕ
  op : Fin n → ℕ
  setup_le : setup ≤ (d+m)*C*levels d
  cleanup_le : cleanup ≤ (d+m)*C*levels d
  op_le : ∀ i, op i ≤ C*levels d

variable {d C b q : ℕ}

def work (a : Invocation d m C b) := a.setup + a.cleanup + ∑ i, a.op i

theorem invocation (a : Invocation d m C b) (hd : d ≤ 2*m) :
    work a ≤ (12+b)*m*C*(levels d)^2 := by
  have h := global_bound a.cost a.cap a.schedule
  have op : (∑ i, a.op i) ≤ a.n*(C*levels d) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => a.op_le i)
  have hl : 1 ≤ levels d := Nat.succ_pos _
  have hh : 12+b*levels d ≤ (12+b)*levels d := by rw [add_mul]; omega
  have budget : d+m+(d+m)+a.n ≤ (12+b)*levels d*m := by
    have z := Nat.mul_le_mul_right m hh
    rw [add_mul] at z h
    omega
  calc
    work a ≤ (d+m)*C*levels d + (d+m)*C*levels d + a.n*(C*levels d) :=
      Nat.add_le_add (Nat.add_le_add a.setup_le a.cleanup_le) op
    _ = (d+m+(d+m)+a.n)*C*levels d := by ring
    _ ≤ (12+b)*levels d*m*C*levels d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ budget)
    _ = _ := by ring

structure Projection (d m C b q : ℕ) where
  calls : ℕ
  search : calls ≤ 10+q*levels d+3
  forests : Fin calls → Invocation d m C b
  extra : ℕ
  scans : extra ≤ 2*(d+m)*C

def projectionCost (z : Projection d m C b q) := (∑ i, work (z.forests i)) + z.extra

theorem projection_bound (z : Projection d m C b q) (hd : d ≤ 2*m) :
    projectionCost z ≤ (10+q*levels d+3)*((12+b)*m*C*(levels d)^2)+2*(d+m)*C := by
  apply Nat.add_le_add _ z.scans
  apply le_trans _ (Nat.mul_le_mul_right _ z.search)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => invocation (z.forests i) hd)

/-- Sum the work of all 100 head projections and the tail at each update.
The matvec price includes vector arithmetic on the same dimension. -/
theorem recovery_time (tx it : ℕ) (hd : d ≤ 2*m)
    (z : Fin it → Fin 101 → Projection d m C b q) :
    (∑ i, (2*tx+∑ j, projectionCost (z i j))) ≤
      it*(2*tx+101*((13+q)*(12+b)+6)*m*C*(levels d)^3) := by
  apply le_trans _ (nearlyLinear (C := C) tx q b it hd)
  have each (i : Fin it) : (2*tx+∑ j, projectionCost (z i j)) ≤ iteration tx d m C b q := by
    unfold iteration
    apply Nat.add_le_add_left
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => projection_bound (z i j) hd)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
end Papers.Graph.Schedule
