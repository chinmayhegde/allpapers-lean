import Papers.Subspaces.Grid

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))
variable {A : Finset (Fin n × Fin n)} {i j : ℕ} {U V : Submodule ℝ (Graph.Vec (Fin n × Fin n))} {c : Slice}

def mass (x : Img) (U : Space) := ‖P U x‖^2

theorem mass_mono (x : Img) (h : U ≤ V) : mass x U ≤ mass x V := by
  have g := gain U V x
  rw [sup_eq_right.mpr h] at g
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans g

theorem mass_max (x : Img) (U : Space) : mass x U ≤ ‖x‖^2 := by
  unfold mass
  linarith only [energy U x,sq_nonneg ‖x-P U x‖]

theorem orthogonal_children (l : Hist (yes A c) i U) (r : Hist (no A c) j V)
    {u v : Img} (hu : u ∈ U) (hv : v ∈ V) : ⟪u,v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  intro p _
  by_cases h : test c p
  · rw [r.support hv p (by simp [no,h]),inner_zero_right]
  · rw [l.support hu p (by simp [yes,h]),inner_zero_left]

theorem split_mass (x : Img) (l : Hist (yes A c) i U) (r : Hist (no A c) j V) :
    mass x (U ⊔ V) = mass x U + mass x V := by
  have a : P U x ∈ U := (U.orthogonalProjection x).property
  have b : P V x ∈ V := (V.orthogonalProjection x).property
  have e : P (U ⊔ V) x = P U x + P V x := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
      (Submodule.add_mem_sup a b)
    intro w hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    have p : ⟪x-P U x,u⟫_ℝ = 0 := U.orthogonalProjection_inner_eq_zero x u hu
    have q : ⟪x-P V x,v⟫_ℝ = 0 := V.orthogonalProjection_inner_eq_zero x v hv
    have z : ⟪P V x,u⟫_ℝ = 0 := by rw [real_inner_comm,orthogonal_children l r hu b]
    rw [inner_add_right,← sub_sub,inner_sub_left,p,z,sub_right_comm,inner_sub_left,q,
      orthogonal_children l r a hv]
    ring
  unfold mass
  rw [e,norm_add_sq_real,orthogonal_children l r a b]
  ring

end
end Papers.Subspaces.Grid
