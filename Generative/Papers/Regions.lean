import Papers.Embedding
import Mathlib.Combinatorics.SetFamily.Shatter

open Finset Module MeasureTheory Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.Regions
noncomputable section
variable {D E F : Type} [Fintype D] [DecidableEq D] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]

def patterns (Z : E →ₗ[ℝ] (D → ℝ)) : Finset (Finset D) := by
  classical
  exact univ.filter (fun p => ∃ w, ∀ i, i ∈ p ↔ 0 < Z w i)

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem mem_patterns (Z : E →ₗ[ℝ] (D → ℝ)) (p : Finset D) :
    p ∈ patterns Z ↔ ∃ w, ∀ i, i ∈ p ↔ 0 < Z w i := by
  classical
  simp [patterns]

omit [FiniteDimensional ℝ E] in
/-- A shattered collection of homogeneous threshold tests must consist
of independent linear forms. Strict positivity assigns a zero to the off side. -/
theorem independent (Z : E →ₗ[ℝ] (D → ℝ)) {s : Finset D} (h : (patterns Z).Shatters s) :
    LinearIndependent ℝ (fun i : s => (LinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) i.val).comp Z) := by
  rw [Fintype.linearIndependent_iff]
  intro g eq i
  have aux (f : s → ℝ) (zero : ∀ w, ∑ j : s, f j * Z w j = 0) (pos : 0 < f i) : False := by
    let t := s.filter (fun x => ∃ j : s, j.val = x ∧ 0 < f j)
    obtain ⟨u,hu,a⟩ := h (filter_subset _ s : t ⊆ s)
    obtain ⟨w,hw⟩ := (mem_patterns Z u).mp hu
    have sign (j : s) : 0 < Z w j ↔ 0 < f j := by
      rw [← hw,← show (j.val ∈ s ∩ u) ↔ j.val ∈ u by simp [j.property],a]
      simp [t,j.property]
    have nn (j : s) (_ : j ∈ univ) : 0 ≤ f j * Z w j := by
      by_cases b : 0 < f j
      · exact mul_nonneg b.le ((sign j).mpr b).le
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp b) (not_lt.mp (mt (sign j).mp b))
    exact (sum_pos' nn ⟨i,mem_univ _,mul_pos pos ((sign i).mpr pos)⟩).ne' (zero w)
  have zero (w : E) : ∑ j : s, g j * Z w j = 0 := by
    have e := LinearMap.congr_fun eq w
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,smul_eq_mul,LinearMap.zero_apply] using e
  exact le_antisymm (not_lt.mp (aux g zero))
    (neg_nonpos.mp (not_lt.mp (aux (fun j => -g j) (fun w => by
      simp only [neg_mul,sum_neg_distrib,zero,neg_zero]))))

theorem count (Z : E →ₗ[ℝ] (D → ℝ)) :
    (patterns Z).card ≤ (Fintype.card D + 1)^finrank ℝ E := by
  have vc : (patterns Z).vcDim ≤ finrank ℝ E := by
    apply Finset.sup_le
    intro s hs
    have li := independent Z (mem_shatterer.mp hs)
    simpa [finrank_linearMap ℝ ℝ E ℝ] using li.fintype_card_le_finrank
  apply (card_le_card_shatterer _).trans
  apply card_shatterer_le_sum_vcDim.trans
  rw [add_pow]
  apply le_trans (b := ∑ j ∈ range (finrank ℝ E + 1), (Fintype.card D).choose j)
  · exact sum_le_sum_of_subset (fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp hj).trans vc)))
  apply sum_le_sum
  intro j hj
  rw [one_pow,mul_one]
  exact (Nat.choose_le_pow _ _).trans (Nat.le_mul_of_pos_right _
    (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))))

def mask (p : Finset D) (Z : E →ₗ[ℝ] (D → ℝ)) : E →ₗ[ℝ] (D → ℝ) :=
  LinearMap.pi fun i => if i ∈ p then (LinearMap.proj i).comp Z else 0

def relu (v : D → ℝ) (i : D) := max 0 (v i)

omit [FiniteDimensional ℝ E] in
theorem select (Z : E →ₗ[ℝ] (D → ℝ)) (w : E) :
    ∃ p ∈ patterns Z, mask p Z w = relu (Z w) := by
  refine ⟨univ.filter (fun i => 0 < Z w i), (mem_patterns _ _).mpr ⟨w,by simp⟩,?_⟩
  funext i
  by_cases h : 0 < Z w i
  · simp [mask,relu,h,max_eq_right h.le]
  simp [mask,relu,h,max_eq_left (not_lt.mp h)]

def Pieces (f : E → F) (N : ℕ) :=
  ∃ T : Finset (E →ₗ[ℝ] F), T.card ≤ N ∧ ∀ x, ∃ A ∈ T, A x = f x

omit [FiniteDimensional ℝ E] in
theorem linear (A : E →ₗ[ℝ] F) : Pieces A 1 :=
  ⟨{A},by simp,fun _ => ⟨A,by simp,rfl⟩⟩

variable {f : E → F} {N : ℕ}
theorem layer (h : Pieces f N) (W : F →ₗ[ℝ] (D → ℝ)) :
    Pieces (fun x => relu (W (f x))) (N * (Fintype.card D+1)^finrank ℝ E) := by
  classical
  obtain ⟨T,num,hT⟩ := h
  let B := fun A : E →ₗ[ℝ] F => (patterns (W.comp A)).image (fun p => mask p (W.comp A))
  refine ⟨T.biUnion B,?_,fun x => ?_⟩
  · apply card_biUnion_le.trans
    apply le_trans (b := ∑ _i ∈ T, (Fintype.card D+1)^finrank ℝ E)
    · exact sum_le_sum fun A _ => card_image_le.trans (count (W.comp A))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ num
  obtain ⟨A,ha,e⟩ := hT x
  obtain ⟨p,hp,b⟩ := select (W.comp A) x
  refine ⟨_,mem_biUnion.mpr ⟨A,ha,mem_image_of_mem _ hp⟩,?_⟩
  simpa only [LinearMap.comp_apply,e] using b

omit [FiniteDimensional ℝ E] in
theorem output {G : Type} [AddCommGroup G] [Module ℝ G]
    (h : Pieces f N) (W : F →ₗ[ℝ] G) : Pieces (fun x => W (f x)) N := by
  classical
  obtain ⟨T,num,hT⟩ := h
  refine ⟨T.image (fun A => W.comp A),card_image_le.trans num,fun x => ?_⟩
  obtain ⟨A,ha,e⟩ := hT x
  exact ⟨_,mem_image_of_mem _ ha,by simp [e]⟩

/-- The same input dimension bounds every layer, independently of depth. -/
theorem deep {d : ℕ} (A : E →ₗ[ℝ] (D → ℝ)) (W : ℕ → (D → ℝ) →ₗ[ℝ] (D → ℝ))
    (G : ℕ → E → D → ℝ) (start : G 0 = A)
    (step : ∀ i x, G (i+1) x = relu (W i (G i x))) :
    Pieces (G d) ((Fintype.card D+1)^(finrank ℝ E*d)) := by
  induction d with
  | zero => simpa [start] using linear A
  | succ d ih =>
    rw [funext (step d),Nat.mul_succ,pow_add]
    exact layer ih (W d)

theorem embed {V : Type} [Fintype V] {g : E → Vec V} (h : Pieces g N)
    {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 2) :
    iid V n {r | ¬REC (matrix r) (Set.range g) a} ≤
    (N:ℝ≥0∞)^2 * risk n (2*finrank ℝ E) a := by
  obtain ⟨T,num,hT⟩ := h
  apply le_trans (secants hn ha hb T LinearMap.range
    (fun A _ => LinearMap.finrank_range_le A) ?_)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by simp) (by exact_mod_cast num) _) (by simp)
  rintro _ ⟨x,rfl⟩
  obtain ⟨A,ha,e⟩ := hT x
  exact ⟨A,ha,x,e⟩
end
end Papers.Regions
