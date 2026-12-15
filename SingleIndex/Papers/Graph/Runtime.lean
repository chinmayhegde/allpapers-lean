import Papers.Graph.Heap
import Papers.Graph.Search

namespace Papers.Graph.Runtime

/-- Weighted union by size. The representative of the smaller cluster
gets a parent and a relative offset preserving all previously stored sums. -/
inductive Path : ℕ → ℕ → ℤ → ℤ → Prop
  | root (v : ℤ) : Path 1 0 v v
  | retain {m n d v x} : Path m d v x → 0 < n → Path (m+n) d v x
  | attach {m n d v x} : Path m d v x → m ≤ n → (old new : ℤ) →
      Path (m+n) (d+1) (v+old) (x+(old-new)+new)

theorem path_spec {m d : ℕ} {v x : ℤ} (p : Path m d v x) : v = x ∧ 2^d ≤ m := by
  induction p with
  | root => simp
  | retain _ _ ih => exact ⟨ih.1,by omega⟩
  | attach _ _ _ _ ih => rw [pow_succ]; constructor <;> omega

theorem lookup {m d N : ℕ} {v x : ℤ} (p : Path m d v x) (h : m ≤ N) :
    v = x ∧ d ≤ N.log2 := by
  obtain ⟨a,b⟩ := path_spec p
  have pos : 0 < 2^d := by positivity
  exact ⟨a,(Nat.le_log2 (by omega)).mpr (b.trans h)⟩

/-- The two counters are live roots and active roots. An active-inactive
merge does not decrease the active count. Each structural event decreases
their sum, even when several events occur at the same time. -/
inductive Growth : ℕ → ℕ → ℕ → Prop
  | stop (m a : ℕ) : Growth m a 0
  | deactivate {m a n} : Growth m a n → Growth m (a+1) (n+1)
  | both {m a n} : Growth m a n → Growth (m+1) (a+1) (n+1)
  | wake {m a n} : Growth m a n → Growth (m+1) a (n+1)

theorem structural {m a n : ℕ} (h : Growth m a n) : n ≤ m+a := by
  induction h <;> omega

/-- C counts machine operations per event per logarithmic level, including
heap updates and weighted finds. Initialization and pruning each receive
one charge per vertex and edge. Internal edges can leave two stale entries. -/
structure Run (d m bits C : ℕ) where
  ticks : Fin m → ℕ
  count : Fin m → ℕ
  cap : ∀ e, ticks e < 2^bits
  events : ∀ e, Alarms (ticks e) (count e)
  changes : ℕ
  stage : Growth d d changes
  discarded : ℕ
  stale : discarded ≤ 2*m
  work : ℕ
  charge : work ≤ (2*(d+m)+changes+discarded+∑ i, count i) * C * (d.log2+1)

variable {d m bits C : ℕ}

/-- A non-asymptotic O((V + (1+bits)E) log(V+1)) inequality. -/
theorem theorem28 (r : Run d m bits C) :
    r.work ≤ (4*d+(4+bits)*m)*C*(d.log2+1) := by
  have e := corollary27 Finset.univ r.ticks r.count bits
    (fun i _ => r.events i) (fun i _ => r.cap i)
  simp only [Finset.card_univ,Fintype.card_fin] at e
  apply r.charge.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have hc := structural r.stage
  have hd := r.stale
  rw [add_mul, Nat.mul_comm bits]
  omega

def levels (d : ℕ) := d.log2+1

theorem fast (r : Run d m bits C) (hd : d ≤ 2*m) {b : ℕ} (hb : bits ≤ b*levels d) :
    r.work ≤ (12+b)*m*C*(levels d)^2 := by
  have a : 1 ≤ levels d := Nat.succ_pos _
  calc
    _ ≤ (4*d+(4+bits)*m)*C*levels d := theorem28 r
    _ ≤ ((12+b)*levels d*m)*C*levels d := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      have z : 12+bits ≤ (12+b)*levels d := by rw [add_mul]; omega
      have t := Nat.mul_le_mul_right m z
      rw [add_mul] at t
      rw [add_mul]
      omega
    _ = _ := by ring

/-- Sufficient bisection depth from a polynomial prize ratio. -/
theorem rounds {G P : ℝ} (gp : 0 < G) {b : ℕ}
    (hp : P ≤ (d:ℝ)^b*G) : 676*P ≤ 2^(10+b*levels d)*G := by
  have hd : (d:ℝ) ≤ 2^levels d := by exact_mod_cast (Nat.lt_log2_self (n := d)).le
  have bd := pow_le_pow_left₀ (Nat.cast_nonneg d) hd b
  rw [← pow_mul, Nat.mul_comm] at bd
  rw [pow_add]
  have h := hp.trans (mul_le_mul_of_nonneg_right bd gp.le)
  linarith only [h,show 0 ≤ (2:ℝ)^(b*levels d)*G by positivity]

/-- 100 boosted calls and one tail per outer round. Budget n+3 calls
per search to allow recomputing both endpoints. The extra term covers
two linear scans, including proportional pruning. -/
def iteration (tx d m C b q : ℕ) :=
  2*tx + 101*((10+q*levels d+3)*((12+b)*m*C*(levels d)^2)+2*(d+m)*C)

theorem nearlyLinear (tx q b it : ℕ) (hd : d ≤ 2*m) :
    it*iteration tx d m C b q ≤
      it*(2*tx + 101*((13+q)*(12+b)+6)*m*C*(levels d)^3) := by
  have hl : 1 ≤ levels d := Nat.succ_pos _
  have h3 : 1 ≤ (levels d)^3 := by exact one_le_pow₀ hl
  have ha : 10+q*levels d+3 ≤ (13+q)*levels d := by rw [add_mul]; omega
  have h := Nat.mul_le_mul_right ((12+b)*m*C*(levels d)^2) ha
  have r : 2*(d+m)*C ≤ 6*m*C*(levels d)^3 := by
    apply le_trans (b := 6*m*C)
    · exact Nat.mul_le_mul_right C (by omega)
    simpa using Nat.mul_le_mul_left (6*m*C) h3
  unfold iteration
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply le_trans (Nat.mul_le_mul_left 101 (Nat.add_le_add h r))
  exact le_of_eq (by ring)
end Papers.Graph.Runtime
