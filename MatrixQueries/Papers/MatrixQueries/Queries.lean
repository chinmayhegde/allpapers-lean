import Papers.MatrixQueries.Loop

open Finset Real
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical

variable {V I J : Type} [Fintype V] [Fintype I] {n m t r q : ℕ} {ε M : ℝ}

def rows (A : I → V → ℝ) (x : Fin m → I → Bool) :=
  scaled (fun v i => A i v) x

def residuals (A : I → V → ℝ) (B : J → I → V → ℝ) := fun j => A-B j

omit [Fintype I] in
theorem sub_scaled (A B : I → V → ℝ) (u : Fin n → V → Bool) :
    scaled (A-B) u = scaled A u - scaled B u := by
  funext a i
  simp [scaled,mul_sub,sum_sub_distrib]

variable [NeZero r] [Nonempty J]

/-- This decision function sees only the left measurements W.
The final minimax comparison uses differences of known candidates. -/
def observe (W : Fin m → V → ℝ) (B : J → I → V → ℝ) (u : Batch V r n)
    (ε M : ℝ) (S R : Finset J) (x : Fin m → I → Bool) : J ⊕ Fin r :=
  let f := fun a j => error (scaled W (u a) - scaled (rows (B j) x) (u a))
  let b := fun a => winner R (f a)
  if h : ∃ a, (1+ε/6)*M < f a (b a) then .inr h.choose
  else .inl (winner S fun j => univ.sup' univ_nonempty fun a =>
    ‖flat (scaled (B j - B (b a)) (u a))‖)

theorem observe_eq (A : I → V → ℝ) (B : J → I → V → ℝ) (u : Batch V r n)
    (S R : Finset J) (x : Fin m → I → Bool) :
    observe (rows A x) B u ε M S R x = decision (residuals A B) u ε M S R x := by
  have comm (D : I → V → ℝ) (a : Fin r) :
      scaled (rows D x) (u a) = fun j i => scaled (scaled D (u a)) x i j := by
    funext j i
    exact (commute D (u a) x i j).symm
  have scores : (fun a j => error (scaled (rows A x) (u a) - scaled (rows (B j) x) (u a))) =
      (fun a j => approx (data (residuals A B) u a j) x) := by
    funext a j
    rw [← show error (scaled (data (residuals A B) u a j) x) =
      approx (data (residuals A B) u a j) x by rw [error,scaled_energy]; rfl]
    rw [comm,comm,data,residuals,sub_scaled,sub_scaled]
    unfold error mass energy
    simp only [Pi.sub_apply]
    rw [sum_comm]
  have dist (b : Fin r → J) : (fun j => univ.sup' univ_nonempty fun a =>
      ‖flat (scaled (B j-B (b a)) (u a))‖) = radius (data (residuals A B) u) b := by
    funext j
    unfold radius
    congr 1
    funext a
    rw [← known A (B (b a)) (B j)]
    rfl
  unfold observe decision
  rw [scores]
  dsimp only
  split
  · rfl
  · rw [dist]

/-- Depth-indexed decision tree. Each internal node requests n right products
and must determine its continuation from those products alone. -/
inductive Plan (V I J : Type) (n : ℕ) : ℕ → Type
  | stop {k} (out : Option J) : Plan V I J n k
  | ask {k} (u : Fin n → V → Bool) (next : (Fin n → I → ℝ) → Plan V I J n k) :
      Plan V I J n (k+1)

def execute (A : I → V → ℝ) : {k : ℕ} → Plan V I J n k → Option J
  | _, .stop out => out
  | _, .ask u next => execute A (next (scaled A u))

def plan (W : Fin m → V → ℝ) (B : J → I → V → ℝ) (u : Fin t → Batch V r n)
    (ε M : ℝ) (ω : Coins J I q m t) : (k : ℕ) → Finset J → Plan V I J n k
  | 0, _ => .stop none
  | k+1, S =>
    if h : k < t then
      let i : Fin t := ⟨k,h⟩
      match observe W B (u i) ε M S (reps S i ω) ω.2 with
      | .inl j => .stop (some j)
      | .inr a => .ask (u i a) fun Y => plan W B u ε M ω k
          (S.filter fun j => error (Y - scaled (B j) (u i a)) ≤ (1+ε/12)*M)
    else .stop none


theorem execute_plan (A : I → V → ℝ) (B : J → I → V → ℝ) (u : Fin t → Batch V r n)
    (ω : Coins J I q m t) (k : ℕ) (S : Finset J) :
    execute A (plan (rows A ω.2) B u ε M ω k S) =
      run (residuals A B) u ε M ω k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [plan,run]
    by_cases h : k < t
    · simp only [dif_pos h,observe_eq]
      cases decision (residuals A B) (u ⟨k,h⟩) ε M S (reps S ⟨k,h⟩ ω) ω.2 with
      | inl => rfl
      | inr a =>
        simp only [execute,ih]
        simp only [keep,← sub_scaled,error,scaled_energy,approx,residuals]
    · simp only [dif_neg h,execute]

end
end Papers.MatrixQueries.Sign.Adaptive
