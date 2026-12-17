import Papers.MatrixQueries.Draws

open Finset Real
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical

variable {V I J : Type} [Fintype V] [Fintype I] [DecidableEq J] {n m r : ℕ}
  {ε M : ℝ}

def flat (C : I → V → ℝ) : EuclideanSpace ℝ (I × V) :=
  (WithLp.equiv 2 _).symm fun p => C p.1 p.2

theorem norm_flat (C : I → V → ℝ) : ‖flat C‖ = error C := by
  rw [← sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp [error,mass,energy,Real.norm_eq_abs,flat]

/-- The left test can be evaluated from the m precomputed left products. -/
theorem commute (A : I → V → ℝ) (u : Fin n → V → Bool) (x : Fin m → I → Bool)
    (i : Fin m) (j : Fin n) :
    scaled (scaled A u) x i j =
      ∑ v, (sign (u j v)/√(n:ℝ))*scaled (fun v i => A i v) x i v := by
  unfold scaled
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem known (A B E : I → V → ℝ) (u : Fin n → V → Bool) :
    scaled (A-B) u - scaled (A-E) u = scaled (E-B) u := by
  funext j i
  simp [scaled,mul_sub,sum_sub_distrib]

abbrev Batch (V : Type) (r n : ℕ) := Fin r → Fin n → V → Bool
def data (C : J → I → V → ℝ) (u : Batch V r n) (a : Fin r) (j : J) :=
  scaled (C j) (u a)

def GoodRight (P : Finset J) (C : J → I → V → ℝ) (best : J) (ε M : ℝ)
    (u : Batch V r n) :=
  (∀ a, approx (C best) (u a) ≤ (1+ε/12)*M) ∧
    ∀ j ∈ P, (3+ε)*M < error (C j) → ∃ a, (3+3*ε/4)*M < approx (C j) (u a)

def radius [NeZero r] (D : Fin r → J → Fin n → I → ℝ) (b : Fin r → J) (j : J) :=
  univ.sup' univ_nonempty fun a => ‖flat (D a (b a))-flat (D a j)‖

omit [DecidableEq J] in
theorem minimax [NeZero r] {S P : Finset J} (hs : S.Nonempty) (sub : S ⊆ P)
    (C : J → I → V → ℝ) (best : J) (hb : best ∈ S) (u : Batch V r n)
    (he : 0 < ε) (hm : 0 ≤ M) (right : GoodRight P C best ε M u)
    (b : Fin r → J) (rep : ∀ a, error (data C u a (b a)) ≤ (1+ε/4)*M) :
    let j := pick hs (radius (data C u) b)
    j ∈ S ∧ error (C j) ≤ (3+ε)*M := by
  intro j
  obtain ⟨mem,h⟩ := (S.exists_min_image (radius (data C u) b) hs).choose_spec
  change j ∈ S at mem
  refine ⟨mem,le_of_not_gt fun bad => ?_⟩
  obtain ⟨a,ha⟩ := right.2 j (sub mem) bad
  have eq (k) (i) : ‖flat (data C u i k)‖ = approx (C k) (u i) := by
    rw [norm_flat,error,data,scaled_energy]; rfl
  have d : radius (data C u) b j ≤ (2+ε/3)*M := by
    refine (h best hb).trans (sup'_le _ _ fun i _ => ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [eq best, norm_flat]
    linarith only [rep i,right.1 i]
  have e : ‖flat (data C u a (b a))-flat (data C u a j)‖ ≤ (2+ε/3)*M :=
    (le_sup' (f := fun i => ‖flat (data C u i (b i))-flat (data C u i j)‖) (mem_univ a)).trans d
  rw [norm_sub_rev] at e
  have z := norm_sub_norm_le (flat (data C u a j)) (flat (data C u a (b a)))
  rw [eq j,norm_flat] at z
  linarith only [z,e,ha,rep a,mul_nonneg he.le hm]

end
end Papers.MatrixQueries.Sign.Adaptive
