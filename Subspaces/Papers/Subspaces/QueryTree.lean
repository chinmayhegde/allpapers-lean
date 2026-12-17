import Papers.Subspaces.Head

namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Img" => Graph.Vec (Fin n × Fin n)

/-- Decision trees indexed by a worst-case budget of physical price queries.
The continuation sees the response, with no other access to the oracle. -/
inductive Search (n : ℕ) : ℕ → Type where
  | done {j} (p : Plan n) : Search n j
  | ask {j} (price : ℝ) (next : Plan n → Search n j) : Search n (j+1)

def Search.eval (O : ℝ → Plan n) : {j : ℕ} → Search n j → Plan n
  | _, .done p => p
  | _, .ask t f => (f (O t)).eval O

def finishHead (x : Img) (hn : 0 < n) (s : ℕ) (L R : Plan n) :=
  let z := if h : 0 < s then (trim_exists x L h).choose else L
  better x (proxy x hn).choose (better x z R)

def bisect (α cap : ℝ) (finish : Plan n → Plan n → Plan n) :
    (j : ℕ) → ℝ → ℝ → Search n (j+2)
  | 0,l,u => .ask (α*l) fun L => .ask (α*u) fun R => .done (finish L R)
  | j+1,l,u =>
    let t := (l+u)/2
    .ask (α*t) fun p =>
      if cap < p.cost then bisect α cap finish j t u else bisect α cap finish j l t

theorem eval_bisect (α cap : ℝ) (finish : Plan n → Plan n → Plan n)
    (O : ℝ → Plan n) (j : ℕ) (l u : ℝ) :
    (bisect α cap finish j l u).eval O =
      let Q := cheap α O
      let b := narrow Q cap j l u
      finish (Q b.1) (Q b.2) := by
  induction j generalizing l u with
  | zero => rfl
  | succ j ih =>
    simp only [bisect,Search.eval,narrow,cheap]
    split <;> apply ih

open Classical in
def headTree (x : Img) (hn : 0 < n) (α τ : ℝ) (k : ℕ) : Search n (rounds n τ+3) :=
  if x = 0 then .done (plain hn)
  else .ask (α*0) fun p =>
    let cap := 2*(α*k)/τ
    if cap < p.cost then
      bisect α cap (finishHead x hn (quota (α*k) τ)) (rounds n τ) 0 (‖x‖^2/(α*k))
    else .done p

theorem eval_headTree (x : Img) (hn : 0 < n) (α τ : ℝ) (k : ℕ)
    (O : ℝ → Plan n) :
    (headTree x hn α τ k).eval O = runHead x hn O α τ k := by
  classical
  simp only [headTree,runHead]
  split
  · rfl
  simp only [Search.eval,cheap]
  split
  · rw [eval_bisect]
    rfl
  rfl

end
end Papers.Subspaces.Grid
