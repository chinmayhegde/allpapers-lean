import Papers.Graph.Alternating

/- The symmetric complete bipartite family, with all copies of a given
pendant edge represented by one entry. Time and growth are in input units.
Each index k < n is a cohort of n leaves. The last index n is the anchor.
A state is recorded when both sets of hubs have gone dormant. -/
namespace Papers.Graph.Alternating
noncomputable section

abbrev Parts := ℝ × ℝ
abbrev Ledger := ℕ → Parts

/-- Every open pendant edge has its free endpoint active. The hub can be
awake or asleep. Stop just before processing ties at an interval endpoint.
When both endpoints grow, a reset at time h = min a b divides the remaining
slack equally. When the hub sleeps, the leaf receives the entire slack. -/
def flow (p : Parts) (d : ℕ) (both : Bool) : Parts :=
  let a := p.1
  let b := p.2
  let h := min a b
  if both then
    if d ≤ h then (a-d,b-d)
    else let u := ((a-h)+(b-h))/2 - (d-h)
         (u,u)
  else if d ≤ a then (a-d,b) else (b-(d-a),0)

def Fits (p : Parts) (paid price : ℕ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 + (paid:ℝ) = price

theorem tight {p : Parts} {c : ℕ} (h : Fits p c c) : p = (0,0) := by
  obtain ⟨a,b,h⟩ := h
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

/-- These formulas require at most one intervening stale event. They
preserve the actual remaining slack up to and including a tight edge. -/
theorem flow_fits {p : Parts} {s c d : ℕ} (both : Bool)
    (h : Fits p s c) (ok : s+d+(if both then d else 0) ≤ c) :
    Fits (flow p d both) (s+d+(if both then d else 0)) c := by
  obtain ⟨a,b,h⟩ := h
  cases both
  · simp only [Bool.false_eq_true,if_false,add_zero] at ok ⊢
    have h' : (s:ℝ)+d ≤ c := by exact_mod_cast ok
    unfold Fits flow
    simp only [Bool.false_eq_true,if_false,Nat.cast_add]
    split <;> dsimp <;> exact ⟨by linarith,by linarith,by linarith⟩
  · simp only [if_true] at ok ⊢
    have h' : (s:ℝ)+d+d ≤ c := by exact_mod_cast ok
    unfold Fits flow
    simp only [if_true,Nat.cast_add]
    split
    · rename_i hm
      obtain ⟨ha,hb⟩ := le_min_iff.mp hm
      dsimp
      exact ⟨by linarith,by linarith,by linarith⟩
    · dsimp
      exact ⟨by linarith,by linarith,by linarith⟩

def fee (n k : ℕ) := if k = n then 10*H n else cost n k
def prize (n k : ℕ) := if k = n then 4*H n else leafPrize n k
def bank (n k : ℕ) := if k = n then 0 else side k
def level (n j x y k : ℕ) := if bank n k = side j then x else y

def Good (n j t x y : ℕ) (f : Ledger) : Prop :=
  ∀ k, j ≤ k → k ≤ n → Fits (f k) (t+level n j x y k) (fee n k)

def Clear (n j t x y : ℕ) : Prop :=
  ∀ k, j ≤ k → k ≤ n → t < prize n k ∧ t+level n j x y k < fee n k

def startParts (n : ℕ) : Ledger := fun k => ((fee n k:ℝ)/2,(fee n k:ℝ)/2)

-- Both banks initially grow for two units. Only right hubs then grow for H.
def initial (n : ℕ) : Ledger := fun k =>
  flow (flow (startParts n k) 2 true) (H n) (decide (bank n k ≠ side 0))

-- First both banks sleep for d, then only the chosen bank grows for b.
def pass (n j d b : ℕ) (f : Ledger) : Ledger := fun k =>
  flow (flow (f k) d false) b (decide (bank n k = side j))

theorem initial_good (n : ℕ) (h : Clear n 0 (H n+2) 2 (H n+2)) :
    Good n 0 (H n+2) 2 (H n+2) (initial n) := by
  intro k hk kn
  have lim := (h k hk kn).2
  have ll : Fits (startParts n k) 0 (fee n k) := by
    simp only [Fits,startParts,Nat.cast_zero]
    exact ⟨by positivity,by positivity,by ring⟩
  have lt : 0+2+(if true then 2 else 0) ≤ fee n k := by
    unfold level at lim
    simp only [if_true]; split at lim <;> omega
  have h0 := flow_fits true ll lt
  have eq : H n+2+level n 0 2 (H n+2) k =
      0+2+(if true then 2 else 0)+H n+
        (if decide (bank n k ≠ side 0) then H n else 0) := by
    by_cases e : bank n k = side 0 <;> simp [level,e] <;> omega
  unfold initial
  rw [eq] at lim ⊢
  exact flow_fits _ h0 lim.le

theorem next_side (j : ℕ) : side (j+1) ≠ side j := by unfold side; omega

theorem level_step (n j x y b k : ℕ) :
    level n (j+1) y (x+b) k =
      level n j x y k + (if decide (bank n k = side j) then b else 0) := by
  have h : bank n k ≤ 1 := by unfold bank side; split <;> omega
  have e := next_side j
  by_cases eq : bank n k = side j
  · simp [level,eq,Ne.symm e]
  have h' : bank n k = side (j+1) := by unfold side at *; omega
  simp [level,eq,h',e]

theorem pass_good {n j t x y u b : ℕ} {f : Ledger}
    (good : Good n j t x y f) (t0 : t ≤ u)
    (clear : Clear n (j+1) (u+b) y (x+b)) :
    Good n (j+1) (u+b) y (x+b) (pass n j (u-t) b f) := by
  intro k hk kn
  have lim := (clear k hk kn).2
  rw [level_step] at lim ⊢
  have eq : u+b+(level n j x y k+(if decide (bank n k = side j) then b else 0)) =
      t+level n j x y k+(u-t)+(if false then (u-t) else 0)+b+
        (if decide (bank n k = side j) then b else 0) := by simp only [Bool.false_eq_true,if_false]; omega
  rw [eq] at lim ⊢
  exact flow_fits _ (flow_fits false (good k (by omega) kn) (by omega)) lim.le

theorem merge_due {n j t x y u : ℕ} {f : Ledger} (hj : j < n)
    (good : Good n j t x y f) (t0 : t ≤ u) (eq : u+x = cost n j) :
    flow (f j) (u-t) false = (0,0) := by
  have h := good j le_rfl hj.le
  simp [level,bank,fee,hj.ne] at h
  have z : t+x+(u-t)+(if false then u-t else 0) = cost n j := by simp only [Bool.false_eq_true,if_false]; omega
  have hf := flow_fits false h z.le
  rw [z] at hf
  exact tight hf

end
end Papers.Graph.Alternating
