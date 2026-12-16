import Papers.ApproxModels.IHT

open scoped InnerProductSpace
open Real Papers.Graph
namespace Papers.ApproxModels
noncomputable section
variable {ι F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M N L : Family ι} {H T : Vec ι → Finset ι} {A : Vec ι →ₗ[ℝ] F}
  {x old : Vec ι} {c d δ : ℝ}

open Papers.Restricted

omit [DecidableEq ι] in
/-- Fact 4 with the domain of the column submatrix made explicit. -/
theorem fact4 (rip : isometry A M δ) (hd : 0 ≤ δ) {s : Finset ι} (hs : down M s)
    (y : F) (v : coord s) :
    ‖LinearMap.adjoint (onSpace A (coord s)) y‖ ≤ √(1+δ)*‖y‖ ∧
    ‖gram A (coord s) v‖ ≤ (1+δ)*‖v‖ ∧ ‖v-gram A (coord s) v‖ ≤ δ*‖v‖ := by
  obtain ⟨t,ht,h⟩ := hs
  have hr : RIP A (coord s) δ := fun u hu => rip t ht u (inc h hu)
  exact ⟨Restricted.adjoint hr hd y,(sandwich hr hd v).2,defect hr hd v⟩

omit [DecidableEq ι] [FiniteDimensional ℝ F] in
theorem exists_fit (A : Vec ι →ₗ[ℝ] F) (y : F) (S : Submodule ℝ (Vec ι)) :
    ∃ z ∈ S, ∀ v ∈ S, ‖y-A z‖ ≤ ‖y-A v‖ := by
  let W := S.map A
  obtain ⟨z,hz,eq⟩ := (W.orthogonalProjection y).property
  refine ⟨z,hz,fun v hv => ?_⟩
  rw [eq,Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ (⟨A v, v,hv,rfl⟩ : W)

def fit (A : Vec ι →ₗ[ℝ] F) (y : F) (S : Submodule ℝ (Vec ι)) :=
  Classical.choose (exists_fit A y S)

def mergeSpace (H : Vec ι → Finset ι) (b z : Vec ι) :=
  coord (active H b) ⊔ coord (supp z)

def cosamp (A : Vec ι →ₗ[ℝ] F) (y : F) (H T : Vec ι → Finset ι) : ℕ → Vec ι
  | 0 => 0
  | n+1 =>
    let z := cosamp A y H T n
    let v := fit A y (mergeSpace H (proxy A y z) z)
    mask (T v) v

theorem cosamp_feasible (ht : truncator M N d T) (A : Vec ι →ₗ[ℝ] F) (y : F)
    (H : Vec ι → Finset ι) (n : ℕ) : allowed N (cosamp A y H T n) := by
  cases n with
  | zero => exact feasible ht A y H 0
  | succ i =>
    let z := cosamp A y H T i
    let v := fit A y (mergeSpace H (proxy A y z) z)
    obtain ⟨s,hs,sub⟩ := (ht v).1
    exact ⟨s,hs,(support_iff.mpr (restrict_mem (T v) v)).trans sub⟩

theorem theorem13 (rip : isometry A (joins (joins M N) L) δ)
    (hx : allowed M x) (hh : selector (joins N M) L c H) (ht : truncator M N d T)
    (e : F) (hd : 0 ≤ δ) (hl : δ < 1) (hc : 0 ≤ c) (ht' : 0 ≤ d)
    (ha : 0 < capture c δ) (hb : capture c δ < 1) (i : ℕ) :
    let z := cosamp A (A x+e) H T
    ‖x-z (i+1)‖ ≤ (1+d) * ((√(1+δ)*(loss c δ*‖x-z i‖ + spill c δ*‖e‖)
      + 2*‖e‖)/√(1-δ)) := by
  intro z
  let b := proxy A (A x+e) (z i)
  let V := coord (active H b)
  let S := mergeSpace H b (z i)
  let v := fit A (A x+e) S
  have sol : v ∈ S ∧ ∀ u ∈ S, ‖A x+e-A v‖ ≤ ‖A x+e-A u‖ :=
    Classical.choose_spec (exists_fit A (A x+e) S)
  obtain ⟨U,hr,hs,h,hc'⟩ := joint rip hx (cosamp_feasible ht A (A x+e) H i) (cleaned hh) b
  have sub : S ≤ U ⊔ V := sup_le le_sup_right (hs.trans le_sup_left)
  have hz : z i ∈ coord (supp (z i)) := support_iff.mp (Finset.Subset.refl _)
  have hfeas : x-v ∈ U ⊔ V := by
    rw [← sub_add_cancel x (z i)]
    exact (U ⊔ V).sub_mem (Submodule.mem_sup_left (U.add_mem hr (hs hz))) (sub sol.1)
  obtain ⟨hp,hu⟩ := unit_loss ha.le hb
  have hstep := am_cosamp (p := b) (e := e) h hr hfeas hd
    (sqrt_nonneg _) (sq_sqrt (by positivity)).ge (sqrt_pos.mpr (sub_pos.mpr hl))
    (sq_sqrt (sub_nonneg.mpr hl.le)).le hc ht' ha.le hp hu
    (fun w => by unfold b proxy; rw [LinearMap.adjoint_inner_left])
    (by rw [project]; exact hc')
    (fun w hw => sol.2 _ (S.add_mem (Submodule.mem_sup_right hz) (Submodule.mem_sup_left hw)))
    (tail_bound ht ht' hx v)
  refine hstep.trans_eq ?_
  unfold spill capture noise
  ring

/-- The printed coefficient can be negative without the Lemma 10 restriction. -/
def printedBeta (c d δ : ℝ) :=
  (1+d)*(√((1+δ)/(1-δ))*(noise c δ/capture c δ + spill c δ) + 2/√(1-δ))

theorem negative_beta : printedBeta 1 1 (3/5) < 0 := by
  have a : capture 1 (3/5) = -1/5 := by norm_num [capture]
  have b : 1 ≤ √(1+(3:ℝ)/5) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have g : √((1+(3:ℝ)/5)/(1-3/5)) = 2 := by
    norm_num
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg 4]
  have q : 0 < loss 1 (3/5) := by rw [loss,a]; positivity
  have p : 0 < noise 1 (3/5) := by unfold noise; positivity
  have t : spill 1 (3/5) ≤ 0 := by
    rw [spill,a]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) p.le) q.le
  have u : 2/√(1-(3:ℝ)/5) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have k : 1/2 ≤ √(1-(3:ℝ)/5) := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
    linarith
  rw [printedBeta,g,a]
  have v : 2 ≤ noise 1 (3/5) := by unfold noise; linarith
  ring_nf at u ⊢
  linarith

end
end Papers.ApproxModels
