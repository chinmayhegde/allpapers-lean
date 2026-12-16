import Papers.Subspaces.Harvest

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

variable {A : Finset (Fin n × Fin n)} {m s : ℕ} {U : Submodule ℝ (Graph.Vec (Fin n × Fin n))}

/-- Cut at a minimal descendant above the threshold. Replace the
removed subtree by one leaf in the complement. -/
theorem fringe (x : Img) (hs : 0 < s) (h : Hist A m U) (box : Box A) (big : s < m) :
    ∃ B i L j R, Box B ∧ Hist B i L ∧ Hist A j R ∧ s < i ∧ i ≤ 2*s ∧
      i+j = m+1 ∧ mass x U ≤ mass x L + mass x R := by
  induction h with
  | leaf e => omega
  | @split S p q Y Z c y z ih ik =>
    obtain ⟨l,r⟩ := children box c
    by_cases a : s < p
    · obtain ⟨B,i,L,j,R,b,u,v,g,d,e,f⟩ := ih l a
      refine ⟨B,i,L,j+q,R ⊔ Z,b,u,.split c v z,g,d,by omega,?_⟩
      rw [split_mass x y z,split_mass x v z]
      linarith
    by_cases b : s < q
    · obtain ⟨B,i,L,j,R,t,u,v,g,d,e,f⟩ := ik r b
      refine ⟨B,i,L,p+j,Y ⊔ R,t,u,.split c y v,g,d,by omega,?_⟩
      rw [split_mass x y z,split_mass x y v]
      linarith
    have w := Hist.split c y z
    exact ⟨_,_,_,_,_,box,w,.leaf w.ne,big,by omega,rfl,le_add_of_nonneg_right (sq_nonneg _)⟩

theorem finish_small (x : Img) (h : Hist univ m U) (low : 2*s < m)
    (high : m ≤ 3*s) {T : ℝ} (en : 2*T ≤ mass x U) : Found x s T := by
  obtain ⟨B,i,L,j,R,t,u,v,g,d,e,f⟩ := fringe x
    (show 0 < m-2*s by omega) h whole (by omega)
  rcases le_total T (mass x L) with a|a
  · obtain ⟨k,W,w,b,le⟩ := surround u t
    exact ⟨k,W,w,by omega,a.trans (mass_mono x le)⟩
  exact ⟨j,R,v,by omega,by linarith⟩

/-- With more than 3s leaves the residual has at least s leaves.
Below that threshold a balanced terminal cut prevents a rounding loss. -/
theorem proportional (x : Img) (hs : 0 < s) {T : ℝ} (ht : 0 ≤ T)
    (h : Hist univ m U) (sm : s ≤ m) (en : m*T ≤ s*mass x U) : Found x s T := by
  induction m using Nat.strong_induction_on generalizing U with
  | h m ih =>
    have sp : (0:ℝ) < s := by exact_mod_cast hs
    by_cases done : m ≤ 2*s
    · refine ⟨_,_,h,by omega,le_of_mul_le_mul_left ?_ sp⟩
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast sm : (s:ℝ) ≤ m) ht).trans en
    by_cases small : m ≤ 3*s
    · apply finish_small x h (by omega) small
      apply le_of_mul_le_mul_left _ sp
      have p : 2*(s:ℝ) ≤ m := by exact_mod_cast (show 2*s ≤ m by omega)
      linarith only [en,mul_le_mul_of_nonneg_right p ht]
    obtain ⟨B,i,L,j,R,t,u,v,g,d,e,f⟩ := fringe x hs h whole (by omega)
    by_cases good : T ≤ mass x L
    · obtain ⟨k,W,w,b,le⟩ := surround u t
      exact ⟨k,W,w,by omega,good.trans (mass_mono x le)⟩
    refine ih j (by omega) v (by omega) ?_
    have p : (s:ℝ)+j ≤ m := by exact_mod_cast (show s+j ≤ m by omega)
    linarith only [en,mul_le_mul_of_nonneg_left f sp.le,
      mul_le_mul_of_nonneg_left (le_of_not_ge good) sp.le,mul_le_mul_of_nonneg_right p ht]

theorem subhistogram (x : Img) (hs : 0 < s) (h : Hist univ m U) (sm : s ≤ m) :
    Found x s ((s:ℝ)/m*mass x U) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hs.trans_le sm
  have nn : 0 ≤ mass x U := sq_nonneg _
  refine proportional x hs (by positivity) h sm ?_
  rw [← mul_assoc,mul_div_cancel₀ _ mp.ne']

end
end Papers.Subspaces.Grid
