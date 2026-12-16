import Papers.ApproxModels.Boost

open Papers.Graph
namespace Papers.ApproxModels.Access
noncomputable section

/-- One step of a read-only input algorithm with explicit output.
Q includes private memory. Internal steps are unchanged by the wrapper. -/
inductive Op (ι Q : Type)
  | read (i : ι) (resume : ℝ → Q)
  | emit (i : ι) (next : Q)
  | tick (next : Q)
  | halt

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] {P : Q → Op ι Q}
  {x : Vec ι} {q : Q} {Y S : Finset ι} {n : ℕ}

/-- Count each action including repeated outputs and termination. -/
inductive Run (P : Q → Op ι Q) (x : Vec ι) : Q → Finset ι → ℕ → Prop
  | halt {q} : P q = .halt → Run P x q ∅ 1
  | read {q i f Y n} : P q = .read i f → Run P x (f (x i)) Y n → Run P x q Y (n+1)
  | tick {q u Y n} : P q = .tick u → Run P x u Y n → Run P x q Y (n+1)
  | emit {q i u Y n} : P q = .emit i u → Run P x u Y n → Run P x q (insert i Y) (n+1)

/-- S is a set of marked addresses, initially empty. On a read charge
a mark test, an input read (even when masked), and the read transition.
Buffer output and mark on return so later reads see the same mask.
Charge one emit, a push, a pop, a test, a mark and an output append
(the latter two only needed for a fresh index). -/
inductive Masked (P : Q → Op ι Q) (x : Vec ι) (S : Finset ι) : Q → Finset ι → ℕ → Prop
  | halt {q} : P q = .halt → Masked P x S q S 1
  | read {q i f Y n} : P q = .read i f →
      Masked P x S (f (if i ∈ S then 0 else x i)) Y n → Masked P x S q Y (n+3)
  | tick {q u Y n} : P q = .tick u → Masked P x S u Y n → Masked P x S q Y (n+1)
  | emit {q i u Y n} : P q = .emit i u → Masked P x S u Y n →
      Masked P x S q (insert i Y) (n+6)

omit [Fintype ι] in
theorem run_pos (e : Run P x q Y n) : 0 < n := by cases e <;> omega

theorem simulate (run : Run P (x-mask S x) q Y n) :
    ∃ k ≤ 6*n, Masked P x S q (S ∪ Y) k := by
  induction run with
  | halt e => exact ⟨1,by decide,by rw [Finset.union_empty]; exact .halt e⟩
  | @read q i f Y n e _ ih =>
    obtain ⟨k,b,t⟩ := ih
    have eq : (x-mask S x) i = if i ∈ S then 0 else x i := by
      by_cases hi : i ∈ S <;> simp [hi]
    rw [eq] at t
    exact ⟨k+3,by omega,.read e t⟩
  | tick e _ ih =>
    obtain ⟨k,b,t⟩ := ih
    exact ⟨k+1,by omega,.tick e t⟩
  | @emit q i u Y n e _ ih =>
    obtain ⟨k,b,t⟩ := ih
    rw [show S ∪ insert i Y = insert i (S ∪ Y) by ext; simp]
    exact ⟨k+6,by omega,.emit e t⟩

inductive Loop (P : Q → Op ι Q) (q : Q) (x : Vec ι) : ℕ → Finset ι → ℕ → Prop
  | start : Loop P q x 0 ∅ 0
  | step {t S Y n k} : Loop P q x t S n → Masked P x S q Y k →
      Loop P q x (t+1) Y (n+k+1)

/-- Theorem 18 in the random-access model with initially clear marks.
Head time includes producing the support as a stream of indices. -/
theorem theorem18 {M L : Family ι} {H : Vec ι → Finset ι} {c p : ℝ}
    (hp : 1 ≤ p) (hc : 0 < c) (hu : c ≤ 1) (hh : lpHead p M L c H)
    (time : ∀ y, ∃ k ≤ n, Run P y q (H y) k) (t : ℕ) :
    lpHead p M (unions L t) ((1-(1-c^p)^t)^(p⁻¹)) (fun y => boost H y t) ∧
    ∀ y, ∃ k ≤ 7*t*n, Loop P q y t (boost H y t) k := by
  refine ⟨(boost_lp hp hc hu hh t).1,?_⟩
  intro y
  induction t with
  | zero => exact ⟨0,Nat.zero_le _,.start⟩
  | succ t ih =>
    obtain ⟨a,b,r⟩ := ih
    obtain ⟨j,d,e⟩ := time (y-mask (boost H y t) y)
    obtain ⟨k,l,f⟩ := simulate e
    have : 0 < j := run_pos e
    exact ⟨a+k+1,by rw [Nat.mul_succ,add_mul]; omega,.step r f⟩

end
end Papers.ApproxModels.Access
