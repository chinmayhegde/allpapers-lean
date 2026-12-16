import Papers.ApproxModels.Tail

open Finset
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

/-- With two rows, both occupied in each column and zero penalty,
swapping the rows is an optimal flow, but its two edges cross. -/
theorem crossing :
    ∃ (Q : Paths 2 2 1) (π : Matching 2 1), Optimal (fun _ => 0) 0 Q π ∧
      Q 0 0 < Q 0 1 ∧ Q 1 (π 0 1) < Q 1 (π 0 0) := by
  refine ⟨fun _ => (OrderIso.refl (Fin 2)).toOrderEmbedding,fun _ => Equiv.swap 0 1,?_,?_⟩
  · intro R σ
    simp [flowCost]
  · simp

/-- At zero price the selected support can strictly beat every budget-zero
competitor. Thus (32) cannot have the budget constraint on its right side. -/
def diagonal (v : Grid 2 1) : ℝ := if v.1 = v.2 then 1 else 0

def diagPaths : Paths 1 2 1 := fun j =>
  ⟨⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩,by
    intro a b; rw [Subsingleton.elim a b]; simp⟩

theorem budget_failure :
    Optimal diagonal 0 diagPaths (fun _ => 1) ∧ tailMass diagonal diagPaths = 0 ∧
    ∀ R : Paths 1 2 1, emd R ≤ 0 → 1 ≤ tailMass diagonal R := by
  have val (Q : Paths 1 2 1) (π : Matching 1 1) :
      flowCost diagonal 0 Q π = -diagonal (0,Q 0 0) + -diagonal (1,Q 1 0) := by
    simp [flowCost,Fintype.sum_prod_type,Fin.sum_univ_two]; ring
  have total : ∑ v, diagonal v = 2 := by
    rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two,diagonal]
  have eq (Q : Paths 1 2 1) :
      tailMass diagonal Q = 2 - diagonal (0,Q 0 0) - diagonal (1,Q 1 0) := by
    have h := lemma31 diagonal 0 Q
    rw [val,zero_mul,add_zero] at h
    unfold tailMass
    linarith only [h,total,sum_add_sum_compl (sites Q) diagonal]
  have hit (j : Fin 2) : diagPaths j 0 = j := rfl
  refine ⟨?_,?_,?_⟩
  · intro R σ
    rw [val,val,hit,hit]
    simp only [diagonal,if_true]
    split_ifs <;> norm_num
  · rw [eq,hit,hit]; norm_num [diagonal]
  intro R h
  have e : R 0 0 = R 1 0 := by
    simpa [emd,cost,travel,sub_eq_zero,Fin.ext_iff] using le_antisymm h (emd_bounds R).1
  rw [eq,e]
  generalize R 1 0 = a
  fin_cases a <;> norm_num [diagonal]

def weights (X : Grid h w → ℝ) (p : ℝ) := fun i => |X i|^p

def residual (X : Grid h w → ℝ) (p : ℝ) (Q : Paths s h w) :=
  (∑ i, |X i - (if i ∈ sites Q then X i else 0)|^p)^(p⁻¹)

theorem residual_eq (X : Grid h w → ℝ) {p : ℝ} (hp : 1 ≤ p) (Q : Paths s h w) :
    residual X p Q = (tailMass (weights X p) Q)^(p⁻¹) := by
  have pn : p ≠ 0 := by linarith
  unfold residual tailMass
  congr 1
  rw [show (sites Q)ᶜ = univ.filter (fun i => i ∉ sites Q) by ext; simp,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hv : i ∈ sites Q <;> simp [hv,weights,pn]

open Classical in
def smallest (μ : Grid h w → ℝ) :=
  let S := (univ.image μ).erase 0
  if hn : S.Nonempty then S.min' hn else 1

theorem minimum_valid (X : Grid h w → ℝ) (p : ℝ) :
    Valid (weights X p) (smallest (weights X p)) := by
  classical
  let μ := weights X p
  let S := (univ.image μ).erase 0
  have mem (i) (hi : μ i ≠ 0) : μ i ∈ S :=
    mem_erase.mpr ⟨hi,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  change Valid μ (if hn : S.Nonempty then S.min' hn else 1)
  split
  next hn =>
    constructor
    · obtain ⟨h0,hm⟩ := mem_erase.mp (S.min'_mem hn)
      obtain ⟨i,_,eq⟩ := mem_image.mp hm
      exact lt_of_le_of_ne (eq ▸ Real.rpow_nonneg (abs_nonneg (X i)) p) h0.symm
    · intro i
      exact or_iff_not_imp_left.mpr (fun hi => min'_le _ _ (mem i hi))
  next hn =>
    exact ⟨zero_lt_one,fun i => Or.inl (by by_contra hi; exact hn ⟨_,mem i hi⟩)⟩

theorem tail_oracle (X : Grid h w → ℝ) {p B δ c : ℝ} (hp : 1 ≤ p)
    {O : ℝ → Paths s h w} (ho : Solver (weights X p) O) (hh : 0 < h)
    (hb : 0 ≤ B) (ht : 0 < δ) (hu : δ < c-1) (R : Paths s h w) (hr : emd R ≤ B) :
    let d := 1+1/(c-δ-1)
    let μ := weights X p
    let Q := tailApprox μ O B d δ (smallest μ)
    emd Q ≤ d*B ∧ residual X p Q ≤ c^(p⁻¹)*residual X p R := by
  intro d μ Q
  rw [residual_eq X hp,residual_eq X hp]
  exact corollary35 (minimum_valid X p) ho hh hb ht hu hp hr

/-- Trace of midpoint comparisons and final endpoint query in Algorithm 6. -/
inductive Queries (O : ℝ → Paths s h w) (B d ε : ℝ) :
    ℝ → ℝ → Paths s h w → ℕ → Prop
  | stop {l r} : l-r ≤ ε → Queries O B d ε l r (O l) 1
  | hit {l r} : ε < l-r → B ≤ emd (O ((l+r)/2)) ∧ emd (O ((l+r)/2)) ≤ d*B →
      Queries O B d ε l r (O ((l+r)/2)) 1
  | high {l r Q n} : ε < l-r → d*B < emd (O ((l+r)/2)) →
      Queries O B d ε l ((l+r)/2) Q n → Queries O B d ε l r Q (n+1)
  | low {l r Q n} : ε < l-r → emd (O ((l+r)/2)) < B →
      Queries O B d ε ((l+r)/2) r Q n → Queries O B d ε l r Q (n+1)

theorem search_cost (O : ℝ → Paths s h w) {B d ε : ℝ} (hb : 0 ≤ B) (hd : 1 < d)
    (n : ℕ) (l r : ℝ) (hw : l-r ≤ 2^n*ε) :
    ∃ k ≤ n+1, Queries O B d ε l r (search O B d ε n l r) k := by
  induction n generalizing l r with
  | zero => exact ⟨1,le_rfl,.stop (by simpa using hw)⟩
  | succ n ih =>
    rw [pow_succ] at hw
    simp only [search]
    split
    next h => exact ⟨1,by omega,.stop h⟩
    next h =>
      have g := lt_of_not_ge h
      split
      next hit => exact ⟨1,by omega,.hit g hit⟩
      next miss =>
        split
        next e =>
          obtain ⟨k,b,t⟩ := ih l ((l+r)/2) (by linarith only [hw])
          exact ⟨k+1,by omega,.high g (lt_of_not_ge (fun u => miss ⟨e.le,u⟩)) t⟩
        next e =>
          obtain ⟨k,b,t⟩ := ih ((l+r)/2) r (by linarith only [hw])
          have u := (le_of_not_gt e).trans (le_mul_of_one_le_left hb hd.le)
          exact ⟨k+1,by omega,.low g (lt_of_not_ge (fun z => miss ⟨z,u⟩)) t⟩

end
end Papers.ApproxModels.EMD
