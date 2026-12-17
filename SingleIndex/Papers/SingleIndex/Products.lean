import Papers.SingleIndex.Entropy

open Set Real MeasureTheory
noncomputable section
namespace Papers.SingleIndex.Space
variable {T U V : Type} [Nonempty T] [Nonempty U] [Nonempty V]
variable (D : Space T) (E : Space U)

/-- Two covers on a common domain can have different centers. Choose a point
from each occupied cell, paying a factor two to keep all centers internal. -/
theorem refinePair (F : Space T) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∃ s, Covers (fun x y => a * D.d x y + b * F.d x y) r s ∧
      s.card ≤ D.number (r/(4*a)) * F.number (r/(4*b)) := by
  classical
  obtain ⟨s, hs, es⟩ := D.minimal (r := r/(4*a)) (by positivity)
  obtain ⟨t, ht, et⟩ := F.minimal (r := r/(4*b)) (by positivity)
  let P (z : T × T) (x : T) := D.d x z.1 ≤ r/(4*a) ∧ F.d x z.2 ≤ r/(4*b)
  let c (z : T × T) := Classical.epsilon (P z)
  refine ⟨(s ×ˢ t).image c, ?_, Finset.card_image_le.trans (by rw [Finset.card_product, es, et])⟩
  intro x
  obtain ⟨u, hu, hxu⟩ := hs x
  obtain ⟨v, hv, hxv⟩ := ht x
  let y := c (u,v)
  have hy : D.d y u ≤ r/(4*a) ∧ F.d y v ≤ r/(4*b) :=
    Classical.epsilon_spec (p := P (u,v)) ⟨x, hxu, hxv⟩
  refine ⟨y, Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, rfl⟩, ?_⟩
  have h₁ : D.d x y ≤ r/(4*a) + r/(4*a) := by
    exact (D.tri x u y).trans (add_le_add hxu ((D.symm u y).le.trans hy.1))
  have h₂ := (F.tri x v y).trans (add_le_add hxv ((F.symm v y).le.trans hy.2))
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le)
    (mul_le_mul_of_nonneg_left h₂ hb.le)).trans
  exact le_of_eq (by field_simp; ring)

def mix (F : Space T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Space T where
  d x y := a * D.d x y + b * F.d x y
  self x := by simp [D.self,F.self]
  symm x y := by rw [D.symm x y,F.symm x y]
  tri x y z := by
    linarith only [mul_le_mul_of_nonneg_left (D.tri x y z) ha.le,
      mul_le_mul_of_nonneg_left (F.tri x y z) hb.le]
  nets _ hr := by
    obtain ⟨s, hs, _⟩ := D.refinePair F ha hb hr
    exact ⟨s,hs⟩

omit [Nonempty T] [Nonempty U] in
theorem pairCover {r : ℝ} (hr : 0 < r) :
    ∃ s, Covers (fun x y : T × U => D.d x.1 y.1 + E.d x.2 y.2) r s ∧
      s.card ≤ D.number (r/2) * E.number (r/2) := by
  obtain ⟨s, hs, es⟩ := D.minimal (r := r/2) (by positivity)
  obtain ⟨t, ht, et⟩ := E.minimal (r := r/2) (by positivity)
  refine ⟨s ×ˢ t, ?_, by rw [Finset.card_product, es, et]⟩
  rintro ⟨x,y⟩
  obtain ⟨u, hu, hx⟩ := hs x
  obtain ⟨v, hv, hy⟩ := ht y
  exact ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, (add_le_add hx hy).trans (by linarith)⟩

def tensor : Space (T × U) where
  d x y := D.d x.1 y.1 + E.d x.2 y.2
  self x := by simp [D.self,E.self]
  symm x y := by rw [D.symm x.1 y.1,E.symm x.2 y.2]
  tri x y z := by linarith [D.tri x.1 y.1 z.1,E.tri x.2 y.2 z.2]
  nets _ hr := by
    obtain ⟨s, hs, _⟩ := D.pairCover E hr
    exact ⟨s,hs⟩

theorem comparison (G : Space V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : Integrable D.H) (he : Integrable E.H)
    (h : ∀ r, 0 < r → G.number r ≤ D.number (r/a) * E.number (r/b)) :
    Integrable G.H ∧ G.J ≤ a * D.J + b * E.J := by
  have hm (r : ℝ) : G.H r ≤ D.H (r/a) + E.H (r/b) := by
    rcases le_or_gt r 0 with hr|hr
    · rw [H, if_neg (not_lt.mpr hr)]
      exact add_nonneg (D.H_nonneg _) (E.H_nonneg _)
    have hx : 0 < r/a := by positivity
    have hy : 0 < r/b := by positivity
    have hn : (G.number r : ℝ) ≤ (D.number (r/a) : ℝ) * E.number (r/b) := by
      exact_mod_cast h r hr
    have hl := log_le_log (lt_of_lt_of_le zero_lt_one (G.one_le hr)) hn
    rw [log_mul (by exact_mod_cast (D.number_pos hx).ne')
      (by exact_mod_cast (E.number_pos hy).ne'), ← G.H_sq hr,
      ← D.H_sq hx, ← E.H_sq hy] at hl
    nlinarith only [hl, D.H_nonneg (r/a), E.H_nonneg (r/b),
      mul_nonneg (D.H_nonneg (r/a)) (E.H_nonneg (r/b))]
  have h₁ := hd.comp_div ha.ne'
  have h₂ := he.comp_div hb.ne'
  have hi : Integrable G.H := (h₁.add h₂).mono' G.H_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs, abs_of_nonneg (G.H_nonneg r)]; exact hm r)
  refine ⟨hi, (integral_mono hi (h₁.add h₂) hm).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, Measure.integral_comp_div, Measure.integral_comp_div,
    abs_of_pos ha, abs_of_pos hb, smul_eq_mul, smul_eq_mul]
  exact le_rfl

theorem lemma16 (F : Space T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : Integrable D.H) (hf : Integrable F.H) :
    Integrable (D.mix F ha hb).H ∧ (D.mix F ha hb).J ≤ 4*a*D.J + 4*b*F.J := by
  apply D.comparison F _ (by positivity) (by positivity) hd hf
  intro r hr
  obtain ⟨s, hs, h⟩ := D.refinePair F ha hb hr
  exact ((D.mix F ha hb).number_le hs).trans h

theorem lemma17 (hd : Integrable D.H) (he : Integrable E.H) :
    Integrable (D.tensor E).H ∧ (D.tensor E).J ≤ 2*D.J + 2*E.J := by
  apply D.comparison E _ (by positivity) (by positivity) hd he
  intro r hr
  obtain ⟨s, hs, h⟩ := D.pairCover E hr
  exact ((D.tensor E).number_le hs).trans h

end Papers.SingleIndex.Space
