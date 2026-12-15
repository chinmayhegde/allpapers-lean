import Papers.Graph.Bursts

namespace Papers.Graph.Alternating
noncomputable section

-- Symmetry reduces the n² cross edges to identical pairs of allowances.
def burst (n : ℕ) := Fintype.card (Fin n × Fin n)

def turn (p : ℕ × ℕ) (b : ℕ) :=
  let s := reset p.1 p.2
  (s.2,s.1-b)

/-- A synchronized growth trace for this family, ending after both banks
have stopped. The indices are the first unmerged cohort, the time, the
two hub growth levels (next bank first), the two cross allowances in
that order, the pendant ledger and the number of stale cross events.
The side conditions test all surviving edges and all remaining budgets.
An anchor and either a pending leaf or its live union prevent early stop. -/
inductive Trace (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → Ledger → ℕ → Prop
  | first :
      0 < n → 2 < H n → H n < H n+2 → H n+2+2 < 2*H n →
      Clear n 0 (H n+2) 2 (H n+2) →
      Good n 0 (H n+2) 2 (H n+2) (initial n) →
      Trace n 0 (H n+2) 2 (H n+2) (turn (0,H n-2) 2) (initial n) (burst n)
  | visit {j t x y u b p f e} :
      Trace n j t x y p f e → j < n → t < u →
      u+x = cost n j → flow (f j) (u-t) false = (0,0) →
      0 < b → u+b = leafPrize n j →
      p.1 = 0 → b < p.2 → x+y+p.2 = 2*H n →
      Clear n (j+1) (u+b) y (x+b) →
      Good n (j+1) (u+b) y (x+b) (pass n j (u-t) b f) →
      Trace n (j+1) (u+b) y (x+b) (turn p b) (pass n j (u-t) b f) (e+burst n)

theorem trace_properties {n j t x y e : ℕ} {p : ℕ × ℕ} {f : Ledger}
    (run : Trace n j t x y p f e) :
    Clear n j t x y ∧ Good n j t x y f ∧ e = n^2*(j+1) := by
  have eq : burst n = n^2 := by simp [burst,sq]
  induction run with
  | first _ _ _ _ cl h => exact ⟨cl,h,by simp [eq]⟩
  | visit _ _ _ _ _ _ _ _ _ _ cl h ih => exact ⟨cl,h,by rw [ih.2.2,eq]; ring⟩

def quiet (n j : ℕ) := H n + 2 + 4*j

theorem same_bank {i k : ℕ} (n : ℕ) (le : i ≤ k) (h : side i = side k) :
    base n i ≤ base n k := by
  unfold base
  rw [h]
  omega

theorem before_merge {n j k : ℕ} (lo : j ≤ k) (hi : k < n) :
    level n j (base n j) (base n (j+1)) k ≤ base n k := by
  simp only [level,bank,if_neg hi.ne]
  split
  · rename_i h
    exact same_bank n lo h.symm
  · rename_i h
    apply same_bank
    · by_contra! hh
      exact h (by rw [show k = j by omega])
    · unfold side at *
      omega

/-- The last index is the anchor. Every other still-unmerged leaf
has positive remaining prize and positive slack through this time.
Since both endpoint growths are nondecreasing this rules out *any*
earlier intervening structural event on these edges. -/
theorem free_until {n j : ℕ} (hj : j ≤ n) :
    Clear n j (quiet n j) (base n j) (base n (j+1)) := by
  intro k lo hi
  by_cases isAnchor : k = n
  · subst k
    simp only [fee,prize,bank,level,if_true,quiet,base]
    rcases (show side j = 0 ∧ side (j+1) = 1 ∨ side j = 1 ∧ side (j+1) = 0 by
      unfold side; omega) with h|h <;>
      simp [h.1,h.2,H] <;> omega
  · simp only [fee,prize,if_neg isAnchor]
    have h := before_merge lo (lt_of_le_of_ne hi isAnchor)
    unfold quiet leafPrize cost wake
    omega

/-- Construct a single joint ledger, carried without reinitialization
through all the changes of activity. No minimum-time assumption on a
pendant merge is needed. Its time is forced by the tightness equation,
and the inequalities for the other cohorts hold up to the next expiry. -/
theorem joint_run {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n) :
    ∃ f e, Trace n j (quiet n j) (base n j) (base n (j+1)) (runEdge n j) f e := by
  induction j with
  | zero =>
    have hc : Clear n 0 (H n+2) 2 (H n+2) := by
      simpa [quiet,base,side,add_comm] using (free_until hj)
    have r := Trace.first (n:=n) (by omega) (by unfold H; omega) (by omega)
      (by unfold H; omega) hc (initial_good n hc)
    refine ⟨initial n,burst n,?_⟩
    simpa [quiet,base,side,runEdge,turn,swapAfterTwo,add_comm] using r
  | succ j ih =>
    obtain ⟨f,e,r⟩ := ih (by omega)
    have g := (trace_properties r).2.1
    have t : quiet n j < wake n j := by unfold quiet wake; omega
    have du := merge_due (show j < n by omega) g t.le (merge_leaf n j).1
    have cl : Clear n (j+1) (wake n j+2) (base n (j+1)) (base n j+2) := by
      rw [← next_visit,show wake n j + 2 = quiet n (j+1) by unfold wake quiet; omega]
      exact free_until hj
    obtain ⟨sl,h⟩ := cross_slack n j (by omega)
    have nr := Trace.visit r (show j < n by omega) t (merge_leaf n j).1 du
      (show 0 < 2 by decide) rfl (by rw [alarms_fire]) (by rw [alarms_fire]; exact lt_of_lt_of_le (by decide : 2 < 4) h)
      (by rw [alarms_fire]; exact sl) cl (pass_good g t.le cl)
    rw [← next_visit,show wake n j + 2 = quiet n (j+1) by unfold wake quiet; omega] at nr
    exact ⟨_,_,nr⟩

/-- The last cohort has merged, all hubs are dormant, and only the
anchor remains active. This is the stopping test for g = 1. -/
theorem full_trace {n : ℕ} (hn : 2 ≤ n) :
    ∃ f, Trace n n (quiet n n) (base n n) (base n (n+1)) (runEdge n n) f (count n) ∧
      quiet n n < 4*H n := by
  obtain ⟨f,e,r⟩ := joint_run hn n le_rfl
  have eq := (trace_properties r).2.2
  rw [← count_bursts] at eq
  exact ⟨f,eq ▸ r,by unfold quiet H; omega⟩

theorem trace_lower_bound (C : ℕ) :
    ∃ j n f e, n = 2^j ∧ 2 ≤ n ∧
      Trace n n (quiet n n) (base n n) (base n (n+1)) (runEdge n n) f e ∧
      C*(j+8)*edges n*(2*j+3) < e := by
  obtain ⟨j,h⟩ := superlinear (C+1)
  have large : 2 ≤ 2^j := by
    cases j with
    | zero => norm_num [count_bursts,edges] at h; omega
    | succ j =>
      rw [pow_succ]
      have h1 : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
      omega
  obtain ⟨f,r,_⟩ := full_trace large
  refine ⟨j,2^j,f,_,rfl,large,r,lt_of_le_of_lt ?_ h⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end
end Papers.Graph.Alternating
