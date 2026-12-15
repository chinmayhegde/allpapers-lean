import Papers.Graph.Events
namespace Papers.Graph.Alternating

/-- Schedule for the complete bipartite example. Times are in the input
units. Side 0 is left and side 1 is right. -/
def H (n : ℕ) := 8*n+8
def wake (n j : ℕ) := H n + 4 + 4*j
def side (j : ℕ) := j%2
def base (n j : ℕ) := 2 + 2*(j/2) + side j*H n
def cost (n j : ℕ) := wake n j + base n j
def leafPrize (n j : ℕ) := wake n j + 2
def rest (n j : ℕ) := H n - 4 - 2*j

theorem wake_order (n j : ℕ) : leafPrize n j + 2 = wake n (j+1) := by
  unfold leafPrize wake; omega

theorem merge_leaf (n j : ℕ) :
    wake n j + base n j = cost n j ∧ leafPrize n j - wake n j = 2 ∧
    ∀ t x : ℕ, t < wake n j → x ≤ base n j → t+x < cost n j := by
  unfold cost leafPrize; exact ⟨rfl,by omega,by intros; omega⟩

theorem next_visit (n j : ℕ) : base n (j+2) = base n j + 2 := by
  unfold base side
  rw [show (j+2)%2 = j%2 by omega]; omega

/-- The sleeping side at phase j has the growth level of the next
side to wake. One side grew for two units since the previous alarm. -/
theorem cross_slack (n j : ℕ) (hj : j ≤ n) :
    base n j + base n (j+1) + rest n j = 2*H n ∧ 4 ≤ rest n j := by
  unfold base side rest
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h
  · rw [h,show (j+1)%2 = 1 by omega,zero_mul,one_mul]
    unfold H; omega
  rw [h,show (j+1)%2 = 0 by omega,one_mul,zero_mul]
  unfold H; omega

/-- Residual slack in active, dormant order. If an event fires and
the other endpoint is inactive, the published rule assigns all the
remaining slack to the active endpoint. -/
def reset (a b : ℕ) := ((a+b,0) : ℕ × ℕ)
def swapAfterTwo (s : ℕ × ℕ) := (s.2,s.1-2)

def runEdge (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => swapAfterTwo (reset 0 (H n-2))
  | j+1 => let s := runEdge n j
           swapAfterTwo (reset s.1 s.2)

theorem alarms_fire (n j : ℕ) :
    runEdge n j = (0,rest n j) := by
  induction j with
  | zero => simp [runEdge,reset,swapAfterTwo,rest]; omega
  | succ j ih => rw [runEdge,ih]; simp [swapAfterTwo,reset,rest]; omega

theorem no_halving (n j : ℕ) (hj : j < n) :
    (runEdge n j).1 = 0 ∧ (runEdge n j).2 > 2 ∧
    (runEdge n j).2 < 2*(runEdge n (j+1)).2 := by
  rw [alarms_fire,alarms_fire]
  simp [rest,H]
  omega

theorem charging_fails (n : ℕ) (hn : 2 ≤ n) :
    H n-2 < 2*(runEdge n 0).2 ∧ (runEdge n 0).2 < 2*(runEdge n 1).2 := by
  rw [alarms_fire,alarms_fire]
  simp [rest,H]; omega

abbrev Burst (n : ℕ) := Fin n × Fin n × Fin (n+1)
def edges (n : ℕ) := 2*n^2+1
def vertices (n : ℕ) := n^2+2*n+1
def count (n : ℕ) := Fintype.card (Burst n)

theorem count_bursts (n : ℕ) : count n = n^2*(n+1) := by
  simp [count,Burst]; ring

theorem max_input (n j : ℕ) (hj : j < n) :
    cost n j ≤ 10*H n ∧ leafPrize n j ≤ 10*H n := by
  unfold cost base side leafPrize wake
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h
  · rw [h,zero_mul]; unfold H; omega
  rw [h,one_mul]; unfold H; omega

theorem scale (j : ℕ) :
    10*H (2^j) < 2^(j+8) ∧ vertices (2^j) < 2^(2*j+3) ∧
    edges (2^j) ≤ 3*(2^j)^2 := by
  have hp : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have hsq : 2^j ≤ (2^j)^2 := by simpa [sq] using Nat.mul_le_mul_left (2^j) hp
  unfold H vertices edges
  rw [pow_add,pow_add (2:ℕ) (2*j),mul_comm 2 j, pow_mul]
  norm_num
  omega

/-- The symbolic replay count exceeds any constant multiple of the
claimed upper bound, even using upper bounds on bits and log size. -/
theorem superlinear (C : ℕ) :
    ∃ j : ℕ, C*(j+8)*edges (2^j)*(2*j+3) < count (2^j) := by
  let j := 3*C+12
  let n := 2^j
  have cp : C+1 ≤ 2^C := Nat.lt_two_pow_self
  have a : j+8 ≤ 20*2^C := by unfold j; omega
  have b : 2*j+3 ≤ 27*2^C := by unfold j; omega
  have q : C*(j+8)*(2*j+3) * 3 < n := by
    calc
      _ ≤ 2^C*(20*2^C)*(27*2^C)*3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a) b)
      _ < n := by
        dsimp [n,j]
        rw [pow_add (2:ℕ) (3*C),Nat.mul_comm 3 C,pow_mul]
        have h : 0 < (2^C)^3 := by positivity
        nlinarith only [h]
  refine ⟨j,?_⟩
  rw [count_bursts]
  change C*(j+8)*edges n*(2*j+3) < n^2*(n+1)
  calc
    _ ≤ C*(j+8)*(3*n^2)*(2*j+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale j).2.2)
    _ = n^2*(C*(j+8)*(2*j+3)*3) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by unfold n; positivity)
end Papers.Graph.Alternating
