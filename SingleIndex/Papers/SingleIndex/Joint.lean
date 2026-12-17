import Papers.SingleIndex.Decomposition
import Papers.SingleIndex.NetChaining

/-! The weight and link pseudometrics in this file are allowed to be
upper bounds. This isolates the two entropy estimates from the sign law. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Papers.SingleIndex.Process.Design
variable {I E W U Ω : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L Δ : ℝ} (D : Design I E W)

def weightDist (L : ℝ) (x y : W) :=
  4*L^2*D.R*‖D.A‖ * polar D.A (D.w x - D.w y)

theorem weight_step (hL : 0 ≤ L) (P : Space W)
    (hp : ∀ x y, D.weightDist L x y ≤ P.d x y)
    (f g : FunctionClass L) (x y : W × W) :
    √(∑ i, (D.pair f g x i - D.pair f g y i)^2) ≤ (P.tensor P).d x y := by
  have h := two_links D.pos hL f.lip f.zero g.lip g.zero D.A
    (D.w x.1,D.w x.2) (D.w y.1,D.w y.2) (D.ball _) (D.ball _) (D.ball _) (D.ball _)
  rw [mul_add] at h
  exact h.trans (add_le_add (hp x.1 y.1) (hp x.2 y.2))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : I → Ω → ℝ} [Nonempty W]

/-- Conditional expectation of the actual fixed-link squared-difference
process in Appendix B, over all pairs of weights. -/
theorem fixed_link (hL : 0 ≤ L) (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (P : Space W) (hi : Integrable P.H) (hp : ∀ x y, D.weightDist L x y ≤ P.d x y)
    (f : FunctionClass L) :
    Integrable (peak (fun x => signs ξ (D.pair f f x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (D.pair f f x)) ω ∂μ) ≤ 1312 * P.J := by
  obtain ⟨hi',hj⟩ := P.lemma17 P hi hi
  obtain ⟨w⟩ := ‹Nonempty W›
  have ha : ∀ i, D.pair f f (w,w) i = 0 := by simp [pair,sqdiff]
  obtain ⟨hy,h⟩ := bernoulli_dudley (P.tensor P) hi' hf ind _ (w,w) ha
    (D.weight_step hL P hp f f)
  exact ⟨hy,by linarith⟩

def joint (t : (FunctionClass L × FunctionClass L) × W × W) :=
  D.pair t.1.1 t.1.2 t.2

def linkDist (S : Finset I) (f g : FunctionClass L) :=
  D.G S f g * (4*D.B L) + 4*(L*D.M)^2 * disc f g * Real.sqrt S.card

/-- Conditional Corollary 23, before estimating the random design's
operator norm and its polar entropy. The full class is indexed by pairs
of actual Lipschitz functions, even when the net U is finite. -/
theorem corollary23_conditional [Nonempty U] (hL : 0 ≤ L)
    (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (P : Space W) (hi : Integrable P.H) (hp : ∀ x y, D.weightDist L x y ≤ P.d x y)
    (S : Finset I) (F : U → FunctionClass L) (Q : Space U) (hj : Integrable Q.H)
    (hq : ∀ x y, D.linkDist S (F x) (F y) ≤ Q.d x y)
    (net : ∀ f : FunctionClass L, ∃ u, ‖D.errors f (F u)‖ * (4*D.B L) ≤ Δ) :
    Integrable (peak (fun x => signs ξ (D.joint (L := L) x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (D.joint (L := L) x)) ω ∂μ) ≤
        2624*(Q.J + P.J) + 2*Δ := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨w⟩ := ‹Nonempty W›
  letI : Nonempty (FunctionClass L) := ⟨F u⟩
  let v (a : U × U) (x : W × W) := D.pair (F a.1) (F a.2) x
  have ha : ∀ i, v (u,u) (w,w) i = 0 := by simp [v,pair,sqdiff]
  have links (a b : U × U) (x : W × W) :
      √(∑ i, (v a x i - v b x i)^2) ≤ (Q.tensor Q).d a b := by
    refine (D.point22 hL S (F a.1) (F a.2) (F b.1) (F b.2) x).2.trans ?_
    refine le_trans ?_ (add_le_add (hq a.1 b.1) (hq a.2 b.2))
    unfold linkDist
    exact le_of_eq (by ring)
  have near (t : (FunctionClass L × FunctionClass L) × W × W) :
      ∃ a x, ∑ i, |D.joint t i - v a x i| ≤ 2*Δ := by
    obtain ⟨a,h₁⟩ := net t.1.1
    obtain ⟨b,h₂⟩ := net t.1.2
    exact ⟨(a,b),t.2,(D.point22 hL S t.1.1 t.1.2 (F a) (F b) t.2).1.trans (by linarith)⟩
  obtain ⟨hi',h₁⟩ := P.lemma17 P hi hi
  obtain ⟨hj',h₂⟩ := Q.lemma17 Q hj hj
  obtain ⟨hy,h⟩ := lemma21_conditional hf ind (Q.tensor Q) (P.tensor P) hj' hi'
    v ((u,u),(w,w)) ha links (fun _ => D.weight_step hL P hp _ _) D.joint near
  exact ⟨hy,by linarith⟩

end Papers.SingleIndex.Process.Design
