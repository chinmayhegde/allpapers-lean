import Papers.ApproxModels.Program

open Finset Real Papers.Graph
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

variable [NeZero h] (μ : Grid h w → ℝ) (B : ℝ)

/-- Subtraction of the previous union implements zeroing in Algorithm 5. -/
def greedy : ℕ → Finset (Grid h w)
  | 0 => ∅
  | i+1 => greedy i ∪ traceSet (pick μ (greedy i) (quota B i))

def chosen (i : ℕ) := pick μ (greedy μ B i) (quota B i)

theorem greedy_step (i : ℕ) :
    greedy μ B (i+1) = greedy μ B i ∪ traceSet (chosen μ B i) := rfl

theorem chosen_best (i : ℕ) :
    Best μ (greedy μ B i) (quota B i) (chosen μ B i) :=
  (Classical.choose_spec (exists_best μ _ _)).1

theorem greedy_mono : Monotone (greedy μ B) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem greedy_eq (s : ℕ) :
    greedy μ B s = footprint (fun i : Fin s => chosen μ B i.val) := by
  have aux (n : ℕ) : greedy μ B n = (range n).biUnion fun i => traceSet (chosen μ B i) := by
    induction n with
    | zero => simp [greedy]
    | succ n ih => rw [greedy_step,ih,range_add_one,biUnion_insert,union_comm]
  rw [aux]
  ext x
  simp only [footprint,mem_biUnion,mem_range,mem_univ,true_and]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩,fun ⟨i,e⟩ => ⟨i.val,i.isLt,e⟩⟩

def harmonicSum (s : ℕ) : ℝ := ∑ i : Fin s, 1 / (i.val+1:ℝ)

theorem greedy_member (cap : s ≤ h) (hb : 0 ≤ B) :
    down (model s (⌈harmonicSum s⌉₊ * B)) (greedy μ B s) := by
  rw [greedy_eq]
  apply complete _ cap
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (harmonicSum s)) hb)
  unfold fare bill harmonicSum
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← moves_eq]
  have u : (moves (chosen μ B i.val) : ℝ) ≤ quota B i.val := by
    exact_mod_cast (chosen_best μ B i.val).1
  rw [one_div,inv_mul_eq_div]
  exact u.trans (Nat.floor_le (by positivity))

omit [NeZero h] in
theorem ranked (Q : Paths s h w) (budget : emd Q ≤ B) :
    ∃ σ : Equiv.Perm (Fin s), ∀ i, moves (strands Q (σ i)) ≤ quota B i.val := by
  let f := fun i => moves (strands Q i)
  let σ := (Tuple.sort f).trans (Equiv.refl _)
  let τ := (Fin.revPerm (n := s)).trans σ
  have anti : Antitone (fun i => f (τ i)) := by
    intro i j h
    exact Tuple.monotone_sort f (show j.rev ≤ i.rev by
      simpa only [Fin.rev_le_rev] using h)
  refine ⟨τ,fun i => ?_⟩
  have p : (∑ j, (f (τ j) : ℝ)) ≤ B := by
    rw [Equiv.sum_comp τ (fun j => (f j : ℝ))]
    simp only [f,moves_eq]
    exact (exact_fare Q).le.trans budget
  have lower : (∑ _j ∈ Iic i, (f (τ i) : ℝ)) ≤ B := by
    apply le_trans _ p
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (Iic i)) (by intros; positivity))
    exact sum_le_sum fun j hj => by exact_mod_cast anti (mem_Iic.mp hj)
  rw [sum_const,Fin.card_Iic,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm] at lower
  exact Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (i.val:ℝ)+1)).mpr lower)

theorem gain (i : ℕ) :
    value μ (traceSet (chosen μ B i) \ greedy μ B i) =
    value μ (greedy μ B (i+1)) - value μ (greedy μ B i) := by
  rw [greedy_step,← union_sdiff_self_eq_union, value,value,value,sum_union disjoint_sdiff]
  ring

/-- Charge each comparator path's still-uncovered sites to its own greedy
step. The total charge is at most the weight of the returned union. -/
theorem half_mass (hn : ∀ v, 0 ≤ μ v) (Q : Paths s h w) (budget : emd Q ≤ B) :
    value μ (sites Q) ≤ 2 * value μ (greedy μ B s) := by
  obtain ⟨σ,hσ⟩ := ranked B Q budget
  let R := greedy μ B s
  let U := fun i => traceSet (strands Q i) \ R
  have eq : sites Q \ R = univ.biUnion U := by
    rw [← exact_sites]
    ext v
    simp [footprint,U,exists_and_right]
  have dj : (↑(univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint U := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    rintro ⟨t,x⟩ a b
    have u : Q t i = x := by simpa [traceSet,strands] using (mem_sdiff.mp a).1
    have v : Q t j = x := by simpa [traceSet,strands] using (mem_sdiff.mp b).1
    exact ne ((Q t).injective (u.trans v.symm))
  have left : value μ (sites Q \ R) ≤ value μ R := by
    rw [eq,value,sum_biUnion dj,← Equiv.sum_comp σ]
    calc
      _ ≤ ∑ i : Fin s, (value μ (greedy μ B (i.val+1))-value μ (greedy μ B i.val)) := by
        apply sum_le_sum
        intro i _
        rw [← gain]
        apply le_trans _ ((chosen_best μ B i.val).2 _ (hσ i))
        exact sum_le_sum_of_subset_of_nonneg
          (by intro v hv; obtain ⟨m,n⟩ := mem_sdiff.mp hv; exact mem_sdiff.mpr ⟨m,fun t => n (greedy_mono μ B i.isLt.le t)⟩) (fun v _ _ => hn v)
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun i => value μ (greedy μ B (i+1))-value μ (greedy μ B i)),
          sum_range_sub (fun i => value μ (greedy μ B i))]
        simp [R,greedy,value]
  have both : value μ (sites Q) ≤ value μ R + value μ (sites Q \ R) := by
    unfold value
    rw [← sum_union disjoint_sdiff,union_sdiff_self_eq_union]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun v _ _ => hn v)
  change _ ≤ 2 * value μ R
  linarith

theorem theorem26 {p : ℝ} (hp : 1 ≤ p) (cap : s ≤ h) (hb : 0 ≤ B) :
    lpHead p (model s B) (model s (⌈harmonicSum s⌉₊ * B)) ((1/4:ℝ)^(p⁻¹))
      (fun X : Vec (Grid h w) => greedy (fun v => |X v|^p) B s) := by
  have pos : 0 < p := by linarith
  rw [lp_equiv pos (by positivity), Real.rpow_inv_rpow (by norm_num) pos.ne']
  intro X
  refine ⟨greedy_member _ B cap hb,?_⟩
  rintro _ ⟨Q,b,rfl⟩
  let ν := fun v => |X v|^p
  change 1/4 * value ν (sites Q) ≤ value ν (greedy ν B s)
  have nn (v) : 0 ≤ ν v := by unfold ν; positivity
  have nonneg : 0 ≤ value ν (sites Q) := sum_nonneg (fun v _ => nn v)
  linarith only [half_mass ν B nn Q b,nonneg]

end
end Papers.ApproxModels.EMD
