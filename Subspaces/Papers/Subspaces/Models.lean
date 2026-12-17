import Papers.Subspaces.Main
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace
open Real
namespace Papers.Subspaces
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Set (Submodule ℝ E)

def Fits (M : Model E) (x : E) := ∃ U ∈ M, x ∈ U

def together (M N : Model E) : Model E :=
  {W | ∃ U ∈ M, ∃ V ∈ N, W = U ⊔ V}

/-- Exactly n summands, allowing repetitions and arbitrary parenthesization. -/
inductive SumOf (M : Model E) : ℕ → Submodule ℝ E → Prop
  | leaf {U} : U ∈ M → SumOf M 1 U
  | merge {i j U V} : SumOf M i U → SumOf M j V → SumOf M (i+j) (U ⊔ V)

def copies (M : Model E) (n : ℕ) : Model E := {U | SumOf M n U}

theorem flatten {M : Model E} {m n : ℕ} {U : Submodule ℝ E}
    (h : SumOf (copies M m) n U) : SumOf M (n*m) U := by
  induction h with
  | leaf h => rw [one_mul]; exact h
  | merge _ _ h g => rw [add_mul]; exact .merge h g

theorem repeat_joint {M N L : Model E} {U V W : Submodule ℝ E}
    (hU : U ∈ M) (hV : V ∈ N) {n : ℕ} (h : SumOf L n W) :
    SumOf (together (together M N) L) n (U ⊔ V ⊔ W) := by
  induction h with
  | leaf h => exact .leaf ⟨_,⟨U,hU,V,hV,rfl⟩,_,h,rfl⟩
  | merge _ _ a b =>
    have e := SumOf.merge a b
    rw [sup_sup_sup_comm, sup_idem] at e
    exact e

variable [FiniteDimensional ℝ E]

def Head (M L : Model E) (c : ℝ) (H : E → Submodule ℝ E) :=
  ∀ x, H x ∈ L ∧ ∀ U ∈ M, c * ‖P U x‖ ≤ ‖P (H x) x‖

def Tail (M N : Model E) (d : ℝ) (T : E → Submodule ℝ E) :=
  ∀ x, T x ∈ N ∧ ∀ U ∈ M, ‖x-P (T x) x‖ ≤ d * ‖x-P U x‖

theorem best_approx (U : Submodule ℝ E) (x : E) {z : E} (hz : z ∈ U) :
    ‖x-P U x‖ ≤ ‖x-z‖ := by
  unfold P
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ (⟨z,hz⟩ : U)

theorem tail_at {M N : Model E} {d : ℝ} {T : E → Submodule ℝ E} (hd : 0 ≤ d)
    (ht : Tail M N d T) {x : E} (hx : Fits M x) (z : E) :
    ‖P (T z) z-z‖ ≤ d*‖x-z‖ := by
  obtain ⟨U,hu,hx⟩ := hx
  rw [norm_sub_rev,norm_sub_rev x]
  exact ((ht z).2 U hu).trans (mul_le_mul_of_nonneg_left (best_approx U z hx) hd)

/-- Algorithm 2, depth zero is the paper's t = 1. -/
def treeHead (H : E → Submodule ℝ E) : ℕ → E → Submodule ℝ E
  | 0 => H
  | n+1 => fun x =>
    let U := treeHead H n x
    U ⊔ treeHead H n (x - P U x)

/-- Execution tree with explicit counts of base calls and internal merges.
Each merge evaluates one residual projection and constructs one sum. -/
inductive Run (H : E → Submodule ℝ E) : E → Submodule ℝ E → ℕ → ℕ → Prop
  | call (x) : Run H x (H x) 1 0
  | merge {x U V i j k l} : Run H x U i j → Run H (x-P U x) V k l →
      Run H x (U ⊔ V) (i+k) (j+l+1)

theorem tree_cost (H : E → Submodule ℝ E) (n : ℕ) (x : E) :
    Run H x (treeHead H n x) (2^n) (2^n-1) := by
  induction n generalizing x with
  | zero => exact .call _
  | succ n ih =>
    have pos : 0 < 2^n := by positivity
    rw [treeHead,pow_succ,show 2^n*2-1 = (2^n-1)+(2^n-1)+1 by omega, Nat.mul_two]
    exact .merge (ih _) (ih _)

def ratio (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => √((ratio a n)^2 + (ratio a n)^2*(1-ratio a n)^2)

theorem ratio_range {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) (n : ℕ) :
    a ≤ ratio a n ∧ ratio a n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl,hb⟩
  | succ n ih =>
    let u := ratio a n
    have hu : 0 < u := ha.trans_le ih.1
    have hv : u ≤ 1 := ih.2
    rw [ratio]
    constructor
    · refine ih.1.trans ?_
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    · apply sqrt_le_iff.mpr
      refine ⟨zero_le_one,?_⟩
      change u^2 + u^2*(1-u)^2 ≤ _
      have le : u^2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg (1-u))]

theorem ratio_budget {a ε : ℝ} (ha : 0 < a) (hb : a ≤ 1) (he : 0 < ε) (n : ℕ)
    (budget : 1 ≤ n*(a*ε)^2) : 1-ε ≤ ratio a n := by
  have grow (i) : 1-ε ≤ ratio a i ∨ i*(a*ε)^2 ≤ (ratio a i)^2 := by
    induction i with
    | zero => right; simp [sq_nonneg]
    | succ i ih =>
      let u := ratio a i
      have hu : a ≤ u := (ratio_range ha hb i).1
      have step : (ratio a (i+1))^2 = u^2+u^2*(1-u)^2 := by
        rw [ratio,sq_sqrt (by positivity)]
      by_cases done : 1-ε ≤ u
      · left
        exact done.trans (le_of_sq_le_sq
          (step.symm ▸ le_add_of_nonneg_right (mul_nonneg (sq_nonneg u) (sq_nonneg (1-u))))
          (ha.le.trans (ratio_range ha hb _).1))
      right
      have prev : i*(a*ε)^2 ≤ u^2 := ih.resolve_left done
      have gain := pow_le_pow_left₀ (mul_nonneg ha.le he.le)
        (mul_le_mul hu (show ε ≤ 1-u by linarith) he.le (ha.le.trans hu)) 2
      rw [Nat.cast_succ,step]
      linarith only [prev,gain]
  rcases grow n with h|h
  · exact h
  have h1 := le_of_sq_le_sq (show (1:ℝ)^2 ≤ ratio a n ^ 2 by linarith)
    (ha.le.trans (ratio_range ha hb n).1)
  linarith

theorem recursive_boost {M L : Model E} {H : E → Submodule ℝ E} {a : ℝ}
    (ha : 0 < a) (hb : a ≤ 1) (h : Head M L a H) (n : ℕ) :
    Head M (copies L (2^n)) (ratio a n) (treeHead H n) := by
  induction n with
  | zero =>
    intro x
    exact ⟨SumOf.leaf (h x).1,(h x).2⟩
  | succ n ih =>
    intro x
    let U := treeHead H n x
    let V := treeHead H n (x-P U x)
    have b := ih (x-P U x)
    rw [treeHead,pow_succ,Nat.mul_two]
    refine ⟨SumOf.merge (ih x).1 b.1, fun T ht => ?_⟩
    have r := ratio_range ha hb n
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,ratio,sq_sqrt (by positivity)]
    exact boost U V T x (ha.le.trans r.1) r.2 ((ih x).2 T ht) (b.2 T ht)

theorem boosted_head {M L : Model E} {H : E → Submodule ℝ E} {a ε : ℝ}
    (ha : 0 < a) (hb : a ≤ 1) (h : Head M L a H) (he : 0 < ε)
    (n : ℕ) (budget : 1 ≤ n*(a*ε)^2) :
    Head M (copies L (2^n)) (1-ε) (treeHead H n) ∧
    ∀ x, Run H x (treeHead H n x) (2^n) (2^n-1) := by
  refine ⟨fun x => ⟨(recursive_boost ha hb h n x).1,fun U hu => ?_⟩,tree_cost H n⟩
  exact (mul_le_mul_of_nonneg_right (ratio_budget ha hb he n budget) (norm_nonneg _)).trans
    ((recursive_boost ha hb h n x).2 U hu)

/-- At smaller depths the same space is represented by duplicating leaves.
Thus the cost hypotheses on the largest model also cover every recursive call. -/
theorem internal_model {M L : Model E} {H : E → Submodule ℝ E} {a : ℝ}
    (ha : 0 < a) (hb : a ≤ 1) (h : Head M L a H) {m n : ℕ} (le : m ≤ n) (x : E) :
    treeHead H m x ∈ copies L (2^n) := by
  induction le with
  | refl => exact (recursive_boost ha hb h _ x).1
  | step _ ih =>
    rw [pow_succ,Nat.mul_two]
    have t := SumOf.merge (M := L) ih ih
    rw [sup_idem] at t
    exact t

end
end Papers.Subspaces
