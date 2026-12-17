import Papers.Subspaces.SplitEnergy

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

def Found (x : Img) (s : ℕ) (T : ℝ) :=
  ∃ j W, Hist univ j W ∧ j ≤ 2*s+4 ∧ T ≤ mass x W

variable {A : Finset (Fin n × Fin n)} {m s : ℕ} {U : Submodule ℝ (Graph.Vec (Fin n × Fin n))}

/-- A bottom-up pass. The residual subtree has at most s leaves.
Each collapse removes at least s leaves at an energy cost below T. -/
theorem harvest (x : Img) (T : ℝ) (hs : 0 < s) (h : Hist A m U) (box : Box A) :
    Found x s T ∨ ∃ j W t, Hist A j W ∧ j ≤ s ∧ t*s+j ≤ m ∧
      mass x U ≤ mass x W + (t:ℝ)*T := by
  induction h with
  | leaf e => exact .inr ⟨1,_,0,.leaf e,hs,by simp,by simp⟩
  | @split S i j L R c l r ih ik =>
    obtain ⟨hl,hr⟩ := children box c
    rcases ih hl with f|⟨p,B,a,u,hp,ap,ea⟩
    · exact .inl f
    rcases ik hr with f|⟨q,C,b,v,hq,bq,eb⟩
    · exact .inl f
    have g := Hist.split c u v
    have size : (a+b)*s+(p+q) ≤ i+j := by rw [add_mul]; omega
    have en : mass x (L ⊔ R) ≤ mass x (B ⊔ C) + ((a+b:ℕ):ℝ)*T := by
      rw [split_mass x l r,split_mass x u v,Nat.cast_add]
      linarith
    by_cases small : p+q ≤ s
    · exact .inr ⟨_,_,_,g,small,size,en⟩
    by_cases good : T ≤ mass x (B ⊔ C)
    · obtain ⟨k,W,w,bound,le⟩ := surround g box
      exact .inl ⟨k,W,w,by omega,good.trans (mass_mono x le)⟩
    refine .inr ⟨1,_,a+b+1,.leaf g.ne,hs,by rw [add_mul,one_mul]; omega,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    have nn : 0 ≤ mass x (block S) := sq_nonneg _
    linarith

/-- At most ceil(m/s) candidates, including the residual at the root. -/
theorem extract (x : Img) (hs : 0 < s) (h : Hist univ m U)
    {T : ℝ} (ht : 0 ≤ T) {q : ℕ} (count : m ≤ q*s)
    (hi : (q:ℝ)*T ≤ mass x U) : Found x s T := by
  rcases harvest x T hs h whole with f|⟨j,W,t,w,hj,b,e⟩
  · exact f
  have lt : t+1 ≤ q := by
    have a := w.bounds.1
    by_contra! k
    have := Nat.mul_le_mul_right s (show q ≤ t by omega)
    omega
  refine ⟨j,W,w,by omega,?_⟩
  have k := mul_le_mul_of_nonneg_right (show ((t+1:ℕ):ℝ) ≤ q by exact_mod_cast lt) ht
  push_cast at k
  linarith

theorem extract_ratio (x : Img) (hs : 0 < s) (h : Hist univ m U) :
    Found x s (s/(m+(s:ℝ))*mass x U) := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have nn : 0 ≤ mass x U := sq_nonneg _
  refine extract x hs h (by positivity) (q := m/s+1) ?_ ?_
  · rw [mul_comm]
    have := Nat.mod_add_div m s
    have := Nat.mod_lt m hs
    rw [mul_add,mul_one]
    omega
  rw [← mul_assoc]
  apply mul_le_of_le_one_left nn
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add (by exact_mod_cast Nat.div_mul_le_self m s) le_rfl

end
end Papers.Subspaces.Grid
