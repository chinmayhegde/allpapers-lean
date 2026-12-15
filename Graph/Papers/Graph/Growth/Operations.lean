import Papers.Graph.Growth.Fast
namespace Papers.Graph.Fast
open Queue
variable {a : Array Root} {x : Nat}

/-- The root weight is an upper bound on the chain, including paths
through previously absorbed representatives. -/
structure Balanced (a : Array Root) : Prop where
  parent : ∀ i < a.size, a[i]!.parent < a.size
  pos : ∀ i < a.size, 1 ≤ a[i]!.count
  cap : ∀ i < a.size, a[i]!.count ≤ a.size
  grow : ∀ i < a.size, a[i]!.parent ≠ i → 2*a[i]!.count ≤ a[a[i]!.parent]!.count

inductive Path (a : Array Root) (now : Int) : Nat → Nat → Int → Prop
  | stop {i} : i < a.size → a[i]!.parent = i →
      Path a now i i (a[i]!.offset + localTime a[i]! now)
  | step {i r t} : i < a.size → a[i]!.parent ≠ i →
      Path a now a[i]!.parent r t → Path a now i r (a[i]!.offset+t)

theorem walk_spec (h : Balanced a) (now : Int) (fuel : Nat)
    (hx : x < a.size) (enough : a.size < 2^fuel*a[x]!.count) (t : Int) :
    ∃ r z, Path a now x r z ∧ walk a now fuel x t = (r,t+z) := by
  induction fuel generalizing x t with
  | zero => simp at enough; exact False.elim (not_lt_of_ge (h.cap _ hx) enough)
  | succ n ih =>
    by_cases eq : a[x]!.parent = x
    · exact ⟨_,_,.stop hx eq,by simp [walk,eq,add_assoc]⟩
    have big : a.size < 2^n*a[a[x]!.parent]!.count := by
      rw [pow_succ,mul_assoc] at enough
      exact enough.trans_le (Nat.mul_le_mul_left _ (h.grow x hx eq))
    obtain ⟨r,z,p,w⟩ := ih (h.parent x hx) big (t+a[x]!.offset)
    exact ⟨r,_,.step hx eq p,by simp [walk,eq,w,add_assoc]⟩

theorem locate_spec (h : Balanced a) (now : Int) (hx : x < a.size) :
    Path a now x (locate a x now).1 (locate a x now).2 := by
  have b : a.size < 2^(a.size.log2+1)*a[x]!.count :=
    (Nat.lt_log2_self).trans_le (Nat.le_mul_of_pos_right _ (h.pos _ hx))
  obtain ⟨r,z,p,w⟩ := walk_spec h now _ hx b 0
  unfold locate
  rw [w,zero_add]; exact p

theorem merge_offsets (u v : Root) (i parent : Nat) (now : Int) (smaller : v.count ≤ u.count) :
    let b := joinRoots u v i parent now
    b.1.parent = i ∧ b.2.parent = i ∧ b.1.count = u.count + v.count ∧
    2*b.2.count ≤ b.1.count ∧
    b.1.offset + localTime b.1 now = u.offset + localTime u now ∧
    b.2.offset + b.1.offset + localTime b.1 now = v.offset + localTime v now ∧
    b.1.deadline - now = u.deadline - localTime u now + (v.deadline - localTime v now) := by
  cases hu : u.live <;> cases hv : v.live <;>
    simp [joinRoots,localTime,hu,hv] <;> omega

/-- The multiset of waiting times is invariant through a merge, including
when the larger representative was asleep and has just reactivated. -/
theorem merge_queues (u v : Root) (i parent : Nat) (now : Int)
    (hu : valid u.queue (localTime u now)) (hv : valid v.queue (localTime v now)) :
    let q := (joinRoots u v i parent now).1.queue
    valid q now ∧ size q = size u.queue + size v.queue ∧
    keys (-now) q = keys (-localTime u now) u.queue + keys (-localTime v now) v.queue := by
  let du := now-localTime u now
  let dv := now-localTime v now
  have a : valid (shift du u.queue) now := by simpa [du] using adjust hu du
  have b : valid (shift dv v.queue) now := by simpa [dv] using adjust hv dv
  obtain ⟨ok,sz,eq⟩ := combine_spec a b
  refine ⟨ok,?_,?_⟩
  · rw [(shift_spec du 0 u.queue).2.2,(shift_spec dv 0 v.queue).2.2] at sz
    exact sz
  specialize eq (-now)
  rw [(shift_spec du (-now) u.queue).1,(shift_spec dv (-now) v.queue).1,
    show -now+du = -localTime u now by unfold du; omega,
    show -now+dv = -localTime v now by unfold dv; omega] at eq
  exact eq

theorem ticket {m i : Nat} (hi : i < m) (gen : Nat) (side : Nat) (hs : side ≤ 1) :
    let id := 2*(gen*m+i)+side
    (id/2)%m = i ∧ (id/2)/m = gen := by
  have pos : 0 < m := by omega
  dsimp only
  rw [show (2*(gen*m+i)+side)/2 = gen*m+i by omega,add_comm (gen*m),mul_comm gen,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt hi,zero_add]
  exact ⟨rfl,rfl⟩

/-- Lazy queue accounting. Each field counts actual operations in an
event category. New local keys can be issued only at initialization or
reset. Each valid local pop creates at most one replacement summary,
plus at most one additional summary at a reset. -/
inductive Usage : Nat → Nat → Nat → Nat → Prop
  | done (localEntries summaries : Nat) : Usage localEntries summaries 0 0
  | ignore {l s r n} : Usage l s r n → Usage l (s+1) r (n+1)
  | pop {l s r n} : Usage l s r n → Usage (l+1) s r (n+1)
  | renew {l s r n} : Usage (l+2) (s+2) r n → Usage (l+1) (s+1) (r+1) (n+1)

theorem lazy_bound {l s r n : Nat} (h : Usage l s r n) : n ≤ l+s+3*r := by
  induction h <;> omega

theorem loop_fuel {d m bits r n : Nat} (h : Usage (2*m) d r n) (cap : r ≤ m*bits) :
    n < fuel d m bits := by
  have q := lazy_bound h
  unfold fuel
  rw [Nat.mul_add m]
  omega
end Papers.Graph.Fast
