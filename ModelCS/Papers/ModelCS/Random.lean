import Papers.ModelCS.Solver
import Papers.Graph.Growth.IID
open MeasureTheory Module Papers.Graph Papers.Graph.Normal
open scoped ENNReal
namespace Papers.ModelCS
noncomputable section

variable {V I : Type} [Fintype V] {n K : ℕ}

/-- Theorem 1, Gaussian case. Finite unions of arbitrary real subspaces.
We use a fixed RIP tolerance with an explicit failure bound. -/
theorem theorem1 (hn : 0 < n) (P : Finset I) (S : I → Submodule ℝ (Vec V))
    (size : ∀ i ∈ P, finrank ℝ (S i) ≤ K) :
    iid V n {r | ¬∀ i ∈ P, RIP (matrix r) (S i) 0.001} ≤ P.card * bound K n := by
  let fail := fun i => {r : Fin n → V → ℝ | ¬RIP (matrix r) (S i) 0.001}
  refine le_trans (b := iid V n (⋃ i ∈ P, fail i)) ?_ ?_
  · apply measure_mono
    intro r bad
    by_contra no
    apply bad
    intro i hi
    by_contra miss
    exact no (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,miss⟩⟩)
  apply (measure_biUnion_finset_le (μ := iid V n) P fail).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := P)
    (fun i hi => subspace (iid_law V hn) _ (size i hi))

variable {M : Finset (Submodule ℝ (Vec V))}

theorem sum_dimension (X Y : Submodule ℝ (Vec V)) :
    finrank ℝ (X ⊔ Y : Submodule ℝ (Vec V)) ≤ finrank ℝ X + finrank ℝ Y := by
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

theorem four_gaussian (hn : 0 < n) (size : ∀ X ∈ M, finrank ℝ X ≤ K) :
    iid V n {r | ¬ FourRIP (matrix r) (M : Set _)} ≤ (M.card:ℝ≥0∞)^4 * bound (4*K) n := by
  let P := M ×ˢ (M ×ˢ (M ×ˢ M))
  let S := fun i : Submodule ℝ (Vec V) × Submodule ℝ (Vec V) ×
      Submodule ℝ (Vec V) × Submodule ℝ (Vec V) => i.1 ⊔ (i.2.1 ⊔ (i.2.2.1 ⊔ i.2.2.2))
  have h : ∀ i ∈ P, finrank ℝ (S i) ≤ 4*K := by
    rintro ⟨X,O,Y,Z⟩ hi
    simp only [P,Finset.mem_product] at hi
    obtain ⟨hx,ho,hy,hz⟩ := hi
    change finrank ℝ (X ⊔ (O ⊔ (Y ⊔ Z)) : Submodule ℝ (Vec V)) ≤ 4*K
    have a := sum_dimension X (O ⊔ (Y ⊔ Z))
    have b := sum_dimension O (Y ⊔ Z)
    have c := sum_dimension Y Z
    have := size X hx
    have := size O ho
    have := size Y hy
    have := size Z hz
    omega
  have card : (P.card:ℝ≥0∞) = (M.card:ℝ≥0∞)^4 := by
    simp [P,Finset.card_product,pow_succ,mul_assoc]
  rw [← card]
  apply le_trans _ (theorem1 hn P S h)
  apply measure_mono
  intro r bad ok
  apply bad
  intro X hx O ho Y hy Z hz u hu
  have a := ok (X,O,Y,Z) (Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr
    ⟨ho,Finset.mem_product.mpr ⟨hy,hz⟩⟩⟩) u hu
  constructor <;> linarith [sq_nonneg ‖u‖]

/-- No RIP or trajectory assumption. All measurements and iterations
are instantiated by a single random array and the finite-family solver. -/
theorem random_cosamp (hn : 0 < n) (hm : M.Nonempty) (size : ∀ X ∈ M, finrank ℝ X ≤ K) :
    iid V n {r | ¬ ∀ x, Model (M : Set _) x → ∀ (e : Vec (Fin n)) (i : ℕ),
      ‖x-(iterates (matrix r) hm (matrix r x+e) i).val‖ ≤ (1/2:ℝ)^i*‖x‖ + 15*‖e‖} ≤
      (M.card:ℝ≥0∞)^4 * bound (4*K) n := by
  apply le_trans _ (four_gaussian hn size)
  apply measure_mono
  intro r bad rip
  exact bad fun _ hx e i => cosamp _ hm rip hx e i

/-- A sufficient Gaussian RAmP bound for a finite family of residual
spaces. Uses the stronger two-sided condition simultaneously across all
blocks, without the sharper level-dependent sample saving in (12). -/
theorem theorem2 (hn : 0 < n) (P : Finset I) (S : I → Submodule ℝ (Vec V))
    (size : ∀ i ∈ P, finrank ℝ (S i) ≤ K) (scale : I → ℝ)
    (hs : ∀ i ∈ P, 1 ≤ scale i) :
    iid V n {r | ¬ ∀ i ∈ P, ∀ x ∈ S i, ‖matrix r x‖ ≤ 1.05*scale i*‖x‖} ≤
      P.card * bound K n := by
  apply le_trans _ (theorem1 hn P S size)
  apply measure_mono
  intro r bad rip
  apply bad
  intro i hi x hx
  have a : ‖matrix r x‖ ≤ 1.05*‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith [(rip i hi x hx).2,sq_nonneg ‖x‖]
  exact a.trans (mul_le_mul_of_nonneg_right (by linarith [hs i hi]) (norm_nonneg _))

end
end Papers.ModelCS
