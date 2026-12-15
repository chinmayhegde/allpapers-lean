import Papers.Graph.Certified
open scoped InnerProductSpace
namespace Papers.Graph
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : Vec ι →ₗ[ℝ] F} {M T H : Family ι} {choose cut : Vec ι → Finset ι}
  {x : Vec ι} {s : Finset ι}

/-- The geometric estimate alone gives asymptotic recovery. Here a positive
minimum missed prize and one exact least-squares update yield equality. -/
theorem exactRecovery (rip : UnionRIP A M T H) (head : Head M T H choose)
    (tail : Tail M T cut) (hs : M s) (hx : x ∈ coord s)
    (a : ℕ → Vec ι) (b : ℕ → Finset ι) (init : a 0 = 0) (start : T (b 0))
    (steps : ∀ i, Step A choose cut (A x) (b i) (b (i+1)) (a i) (a (i+1)))
    (ls : ∀ i, ∃ u z, unions H 100 u ∧ z ∈ coord (b i ∪ u) ∧
      (∀ v ∈ coord (b i ∪ u), ⟪A x-A z,A v⟫_ℝ = 0) ∧ a (i+1) = mask (cut z) z) :
    ∃ N, ∀ j ≥ N, a j = x := by
  by_cases nz : x = 0
  · refine ⟨0,fun j _ => ?_⟩
    have h := (theorem12 (e := 0) rip head tail hs hx a b init start
      (by simpa using steps) j).2.2
    simp [nz] at h
    exact h.trans nz.symm
  obtain ⟨δ,hδ,_,disc⟩ := gap_exists nz
  have pos := Real.sqrt_pos_of_pos hδ
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos pos (norm_pos_iff.mpr nz))
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨n+1,?_⟩
  rintro (_|i) hi
  · omega
  have err := theorem12 (e := 0) rip head tail hs hx a b init start (by simpa using steps) i
  have small : ‖x-a i‖ < Real.sqrt δ := by
    have h := err.2.2
    simp only [norm_zero,mul_zero,add_zero] at h
    apply h.trans_lt
    rw [← lt_div_iff₀ (norm_pos_iff.mpr nz)]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn
  have best := near err.2.1 x
  have missing : ‖x-mask (b i) x‖^2 < δ := by
    have h := pow_lt_pow_left₀ (best.trans_lt small) (norm_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hδ.le] at h
  have supported : x ∈ coord (b i) := by
    have h0 : ‖x-mask (b i) x‖^2 = 0 := by
      have eq : ‖x-mask (b i) x‖^2 = prize x (Finset.univ \ b i) :=
        (complement _ _).trans (remaining _ _)
      rw [eq] at missing ⊢
      exact (disc _).resolve_right (not_le.mpr missing)
    have eq : x = mask (b i) x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    exact eq.symm ▸ restrict_mem _ _
  obtain ⟨u,z,hu,hz,normal,out⟩ := ls i
  have v := (coord (b i ∪ u)).sub_mem (inc Finset.subset_union_left supported) hz
  have normal' := normal _ v
  rw [← map_sub,real_inner_self_eq_norm_sq] at normal'
  have R := rip s hs (b i) err.1 u hu
  have sub : b i ∪ u ⊆ (s ∪ b i) ∪ u :=
    Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _)
  have eq : x = z := by
    have h := (R _ (inc sub v)).1
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖x-z‖]
  rw [out,← eq]
  have q := (tail x).2 s hs
  rw [fixed hx,sub_self,norm_zero,mul_zero] at q
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm q (norm_nonneg _)))).symm
end
end Papers.Graph
