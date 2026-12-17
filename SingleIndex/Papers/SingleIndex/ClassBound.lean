import Papers.SingleIndex.LinkCover
open Real MeasureTheory Filter ProbabilityTheory
noncomputable section
namespace Papers.SingleIndex

namespace Space
variable {T : Type} [Nonempty T]

/-- Permit a zero coefficient in Lemma 16. In particular, the set of rows
below a cutoff can be empty. -/
theorem mix_nonneg (D F : Space T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : Integrable D.H) (hf : Integrable F.H) :
    ∃ G : Space T, (∀ x y, G.d x y = a*D.d x y + b*F.d x y) ∧ Integrable G.H ∧
      G.J ≤ 4*a*D.J + 4*b*F.J := by
  let d (x y : T) := a*D.d x y + b*F.d x y
  have hc (ε : ℝ) (he : 0 < ε) (r : ℝ) (hr : 0 < r) :
      ∃ s, Covers d r s ∧ s.card ≤ D.number (r/(4*(a+ε))) * F.number (r/(4*(b+ε))) := by
    obtain ⟨s,hs,hn⟩ := D.refinePair F (add_pos_of_nonneg_of_pos ha he)
      (add_pos_of_nonneg_of_pos hb he) hr
    refine ⟨s,fun x => ?_,hn⟩
    obtain ⟨y,hy,h⟩ := hs x
    refine ⟨y,hy,le_trans ?_ h⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (D.nonneg _ _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (F.nonneg _ _))
  let G : Space T := {
    d := d
    self := fun x => by simp [d,D.self,F.self]
    symm := fun x y => by unfold d; rw [D.symm x y,F.symm x y]
    tri := fun x y z => by
      unfold d
      linarith only [mul_le_mul_of_nonneg_left (D.tri x y z) ha,
        mul_le_mul_of_nonneg_left (F.tri x y z) hb]
    nets := fun r hr => (hc 1 zero_lt_one r hr).imp (fun _ h => h.1) }
  have h (ε : ℝ) (he : 0 < ε) :
      Integrable G.H ∧ G.J ≤ 4*(a+ε)*D.J + 4*(b+ε)*F.J := by
    apply D.comparison F _ (by positivity) (by positivity) hd hf
    intro r hr
    obtain ⟨s,hs,hn⟩ := hc ε he r hr
    exact (G.number_le hs).trans hn
  refine ⟨G,fun _ _ => rfl,(h 1 zero_lt_one).1, le_of_forall_pos_le_add fun ε he => ?_⟩
  have hn := D.J_nonneg
  have hm := F.J_nonneg
  let t := ε/(4*D.J+4*F.J+1)
  have ht : 0 < t := by unfold t; positivity
  have heq : t*(4*D.J+4*F.J+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [(h t ht).2,heq,ht]

end Space

namespace LogLinks
open Process
variable {L C a η : ℝ} (ha : 0 < a) (hL : 0 < L) (hC : 0 < C)
variable {I E W : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty W]
    (D : Design I E W)

def costLarge (L C : ℝ) := 16*L*C*D.M*D.B L
def costSmall (L : ℝ) (S : Finset I) := 4*(L*D.M)^2*√(S.card:ℝ)

include ha hL hC in
/-- An entropy bound for the actual representatives in a finite net. It
applies to every finite subfamily, without assumptions about interpolation. -/
theorem link_entropy (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1))
    (S : Finset I) (cut : ∀ i ∉ S, a ≤ D.q i * D.M)
    (s : Finset (FunctionClass L)) (hs : s.Nonempty) :
    ∃ Q : Space ↥s, Integrable Q.H ∧
      (∀ f g : ↥s, D.linkDist S f.val g.val ≤ Q.d f g) ∧
      Q.J ≤ 4*costLarge D L C * (16*√10) + 4*costSmall D L S * √(log (s.card:ℝ)) := by
  classical
  letI : Nonempty ↥s := hs.to_subtype
  let v (f : ↥s) := image ha hL hC f.val
  have hn := D.nonneg
  have hR := (norm_nonneg _).trans (D.ball (Classical.arbitrary W))
  have hb : 0 ≤ D.B L := by unfold Design.B; positivity
  have hA : 0 ≤ costLarge D L C := by unfold costLarge; positivity
  have hB : 0 ≤ costSmall D L S := by unfold costSmall; positivity
  obtain ⟨hi,hj⟩ := both.pull_bound v both_bound.1
  obtain ⟨hd,hk⟩ := Space.discrete_bound ↥s
  obtain ⟨Q,hq,hQ,h⟩ := Space.mix_nonneg (both.pull v) (Space.discrete ↥s) hA hB hi hd
  refine ⟨Q,hQ,?_,h.trans ?_⟩
  · intro f g
    rw [hq]
    have he : Design.disc f.val g.val = (Space.discrete ↥s).d f g := by
      simp [Design.disc,Space.discrete,Subtype.val_inj]
    unfold Design.linkDist
    rw [he]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_right (large_error ha hL hC D window S cut f.val g.val)
        (show 0 ≤ 4*D.B L by positivity)).trans_eq ?_
      change _ = costLarge D L C * both.d (image ha hL hC f.val) (image ha hL hC g.val)
      unfold costLarge
      ring
    exact le_of_eq (by unfold costSmall; ring)
  · rw [Fintype.card_coe] at hk
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [both_bound.2]) (by positivity))
      (mul_le_mul_of_nonneg_left hk (by positivity))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : I → Ω → ℝ}

include ha hL hC in
/-- Conditional bound with both link entropy and discretization error
evaluated. Only the weight metric remains as an entropy integral. -/
theorem full_class (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1))
    (S : Finset I) (cut : ∀ i ∉ S, a ≤ D.q i * D.M) (heta : 0 < η)
    (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (P : Space W) (hi : Integrable P.H) (hp : ∀ x y, D.weightDist L x y ≤ P.d x y) :
    Integrable (peak (fun x => signs ξ (D.joint (L := L) x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (D.joint (L := L) x)) ω ∂μ) ≤
        2624 * (4*costLarge D L C * (16*√10) + 4*costSmall D L S * √(160*C/η) + P.J) +
          2 * (L*η*‖profile D a‖*(4*D.B L)) := by
  obtain ⟨s,hs,hn,net⟩ := internal_net ha hL hC D window heta
  letI : Nonempty ↥s := hs.to_subtype
  obtain ⟨Q,hQ,hq,h⟩ := link_entropy ha hL hC D window S cut s hs
  have hR := (norm_nonneg _).trans (D.ball (Classical.arbitrary W))
  have hb : 0 ≤ D.B L := by unfold Design.B; positivity
  have hnet (f : FunctionClass L) : ∃ g : ↥s,
      ‖D.errors f g.val‖ * (4*D.B L) ≤ L*η*‖profile D a‖*(4*D.B L) := by
    obtain ⟨g,hg,he⟩ := net f
    exact ⟨⟨g,hg⟩,mul_le_mul_of_nonneg_right he (by positivity)⟩
  obtain ⟨hy,h'⟩ := D.corollary23_conditional hL.le hf ind P hi hp S Subtype.val Q hQ hq hnet
  have hb' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hn)
    (by unfold costSmall; positivity : 0 ≤ 4*costSmall D L S)
  exact ⟨hy,h'.trans (by linarith only [h,hb'])⟩

end LogLinks
end Papers.SingleIndex
