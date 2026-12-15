import Papers.Graph.Boost
import Papers.ModelCS.Deterministic
import Papers.ApproxModels.Main
open scoped InnerProductSpace
namespace Papers.Graph
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Tail (M T : Family ι) (cut : Vec ι → Finset ι) : Prop :=
  ∀ p, T (cut p) ∧ ∀ s, M s → ‖p-mask (cut p) p‖ ≤ 3*‖p-mask s p‖

def UnionRIP (A : Vec ι →ₗ[ℝ] F) (M T H : Family ι) : Prop :=
  ∀ s, M s → ∀ t, T t → ∀ u, unions H 100 u →
    RIP A (coord ((s ∪ t) ∪ u)) 0.001

/-- Exact restricted least squares, or one restricted Landweber step
started at the current iterate. The latter has fixed matvec cost. -/
def Solve (A : Vec ι →ₗ[ℝ] F) (y : F) (old p : Vec ι) (J : Finset ι) (z : Vec ι) : Prop :=
  (z ∈ coord J ∧ ∀ v ∈ coord J, ⟪y-A z,A v⟫_ℝ = 0) ∨ z = old + mask J p

def Step (A : Vec ι →ₗ[ℝ] F) (choose cut : Vec ι → Finset ι) (y : F)
    (t t' : Finset ι) (old next : Vec ι) : Prop :=
  ∃ p z : Vec ι, (∀ v, ⟪p,v⟫_ℝ = ⟪y-A old,A v⟫_ℝ) ∧
    Solve A y old p (t ∪ boost choose p 100) z ∧ t' = cut z ∧ next = mask t' z

theorem near {s : Finset ι} {x : Vec ι} (hx : x ∈ coord s) (z : Vec ι) :
    ‖z-mask s z‖ ≤ ‖z-x‖ := by
  have h := pairing s z _ ((coord s).sub_mem (restrict_mem s z) hx)
  have eq : z-x = z-mask s z + (mask s z-x) := by abel
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [eq,norm_add_sq_real,inner_sub_left,h]
  nlinarith [sq_nonneg ‖mask s z-x‖]

theorem geometry {H D R N : ℝ} (hr : 0 ≤ R) (hn : 0 ≤ N)
    (py : H^2+D^2 = R^2) (hc : 0.996*R - 4*N ≤ H) :
    D ≤ 0.091*R + 46*N := by
  have cs : 0.996*H+0.088*D ≤ R := by
    apply le_of_sq_le_sq _ hr
    linarith only [sq_nonneg (0.088*H-0.996*D),py,sq_nonneg R]
  linarith

variable {A : Vec ι →ₗ[ℝ] F} {M T H : Family ι} {choose cut : Vec ι → Finset ι}
    {s t t' : Finset ι} {x old next p : Vec ι} {e : F}

theorem identify (rip : UnionRIP A M T H) (head : Head M T H choose)
    (hs : M s) (ht : T t) (hx : x ∈ coord s) (ho : old ∈ coord t)
    (proxy : ∀ v, ⟪p,v⟫_ℝ = ⟪A x+e-A old,A v⟫_ℝ) :
    let J := t ∪ boost choose p 100
    ‖x-old-mask J (x-old)‖ ≤ 0.091*‖x-old‖ + 46*‖e‖ ∧
    ‖mask J (x-old)-mask J p‖ ≤ 0.001*‖x-old‖ + 2*‖e‖ := by
  let u := boost choose p 100
  let J := t ∪ u
  let D := s ∪ t
  let r := x-old
  have hr : r ∈ coord D := (coord D).sub_mem
    (inc Finset.subset_union_left hx) (inc Finset.subset_union_right ho)
  have hR := rip s hs t ht u (boost_mem head p 100)
  have hbound (B : Finset ι) (hB : B ⊆ D ∪ u) :
      ‖mask B r-mask B p‖ ≤ 0.001*‖r‖ + 2*‖e‖ := by
    apply ApproxModels.proxy_error hR (by norm_num) (by norm_num) (by norm_num)
      (inc hB) (inc Finset.subset_union_left hr) (restrict_mem _ _) (restrict_mem _ _)
      (pairing B r)
    intro v hv
    rw [pairing B p v hv,proxy]
    dsimp [r]
    rw [map_sub,add_sub_right_comm]
  have d := hbound D Finset.subset_union_left
  rw [fixed hr] at d
  have j := hbound J (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _))
  refine ⟨geometry (H := ‖mask J r‖) (norm_nonneg _) (norm_nonneg _) ?_ ?_, j⟩
  · have eq := pairing J r _ (restrict_mem J r)
    rw [real_inner_self_eq_norm_sq] at eq
    change ‖mask J r‖^2 + ‖r-mask J r‖^2 = ‖r‖^2
    rw [norm_sub_sq_real,← eq]; ring
  · have larger : ‖mask u p‖ ≤ ‖mask J p‖ :=
      le_of_sq_le_sq (monotone Finset.subset_union_right p) (norm_nonneg _)
    have tri := norm_sub_norm_le (mask J p) (mask J r)
    rw [norm_sub_rev] at tri
    change 0.996*‖r‖-4*‖e‖ ≤ ‖mask J r‖
    have hb : 0.999*‖mask D p‖ ≤ ‖mask u p‖ := boosted head hs ht p
    linarith only [hb,larger,tri,j,d,norm_sub_norm_le r (mask D p),norm_nonneg r,norm_nonneg e]

theorem contraction (rip : UnionRIP A M T H) (head : Head M T H choose)
    (tail : Tail M T cut) (hs : M s) (ht : T t) (hx : x ∈ coord s) (ho : old ∈ coord t)
    (step : Step A choose cut (A x+e) t t' old next) :
    ‖x-next‖ ≤ 0.5*‖x-old‖ + 220*‖e‖ := by
  obtain ⟨p,z,hp,solve,rfl,rfl⟩ := step
  let u := boost choose p 100
  let J := t ∪ u
  let S := (s ∪ t) ∪ u
  obtain ⟨h1,h2⟩ := identify rip head hs ht hx ho hp
  have pr := (tail z).2 s hs
  have close := near hx z
  rw [norm_sub_rev z (mask _ _)] at pr
  rw [norm_sub_rev z x] at close
  have fin := triangle x z (mask (cut z) z)
  rw [norm_sub_rev z (mask _ _)] at fin
  rcases solve with ⟨hz,hn⟩|hz
  · have rr : RIP A (coord S) 0.1 := by
      intro v hv
      obtain ⟨l,r⟩ := rip s hs t ht u (boost_mem head p 100) v hv
      constructor <;> linarith [sq_nonneg ‖v‖]
    have sub : coord J ≤ coord S :=
      inc (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _))
    have xs : x ∈ coord S := inc Finset.subset_union_left (inc Finset.subset_union_left hx)
    have ot : old ∈ coord J := inc Finset.subset_union_left ho
    have ls := ModelCS.estimate (n := e) rr (coord J) sub
      ((coord S).sub_mem xs (sub hz))
      ((coord J).sub_mem ((coord J).add_mem ot (restrict_mem J (x-old))) hz)
      (fun v hv => by rw [map_sub,sub_add_eq_add_sub,hn v hv])
    rw [show x-z-(old+mask J (x-old)-z) = x-old-mask J (x-old) by abel] at ls
    dsimp [J,u] at ls
    linarith only [ls,h1,pr,close,fin,norm_nonneg (x-old),norm_nonneg e]
  · have ez : ‖x-z‖ ≤ 0.092*‖x-old‖ + 48*‖e‖ := by
      rw [hz,← sub_sub]
      dsimp [J,u] at *
      linarith only [h1,h2,triangle (x-old) (mask (t ∪ boost choose p 100) (x-old))
        (mask (t ∪ boost choose p 100) p)]
    linarith only [ez,pr,close,fin,norm_nonneg (x-old),norm_nonneg e]

/-- Corrected deterministic Theorem 12. No logarithm at zero noise. -/
theorem theorem12 (rip : UnionRIP A M T H) (head : Head M T H choose)
    (tail : Tail M T cut) (hs : M s) (hx : x ∈ coord s)
    (a : ℕ → Vec ι) (b : ℕ → Finset ι) (init : a 0 = 0) (start : T (b 0))
    (steps : ∀ i, Step A choose cut (A x+e) (b i) (b (i+1)) (a i) (a (i+1))) (i : ℕ) :
    T (b i) ∧ a i ∈ coord (b i) ∧
    ‖x-a i‖ ≤ (1/2:ℝ)^i*‖x‖ + 440*‖e‖ := by
  induction i with
  | zero =>
    rw [init,sub_zero,pow_zero,one_mul]
    exact ⟨start,(coord _).zero_mem,le_add_of_nonneg_right (by positivity)⟩
  | succ i ih =>
    have h := contraction rip head tail hs ih.1 hx ih.2.1 (steps i)
    obtain ⟨_,z,_,_,hb,ha⟩ := steps i
    refine ⟨hb.symm ▸ (tail z).1,ha.symm ▸ restrict_mem _ _,?_⟩
    rw [pow_succ]
    linarith only [ih.2.2,h]
end
end Papers.Graph
