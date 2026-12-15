import Papers.SingleIndex.GaussianMax
import Papers.SingleIndex.Volumetric

open MeasureTheory Real Set Module
noncomputable section
namespace Papers.SingleIndex.Gaussian
variable {E I W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [Nonempty W] (v : I → E) (u : W → E) {B : ℝ}
    (hb : 0 < B) (hv : ∀ i, ‖v i‖ ≤ B) (hu : ∀ x, ‖u x‖ ≤ 1)

def polarDist (x y : W) := rowNorm v (u x - u y)

include hu hb hv in
theorem polar_mesh {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2*B) :
    ∃ s, Covers (polarDist v u) r s ∧
      (s.card:ℝ) ≤ (24*B/r)^finrank ℝ E := by
  classical
  have h : r/(2*B) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨s,hs,_,hc⟩ := mesh E (by positivity) h
  let P (y : E) (x : W) := dist (u x) y ≤ r/(2*B)/2
  let c (y : E) := Classical.epsilon (P y)
  refine ⟨s.image c, ?_, ?_⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := hc (u x) (hu x)
    have ht : dist (u (c y)) y ≤ r/(2*B)/2 := Classical.epsilon_spec (p := P y) ⟨x,hxy⟩
    refine ⟨c y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,(row_cap v hb.le hv _).trans ?_⟩
    rw [← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ y).trans (add_le_add hxy ht)) hb.le).trans ?_
    have h0 : B * (r/(2*B)/2 + r/(2*B)/2) = r/2 := by field_simp; ring
    linarith only [h0,hr]
  rw [show 12/(r/(2*B)) = 24*B/r by field_simp; ring] at hs
  exact (show ((s.image c).card:ℝ) ≤ s.card by exact_mod_cast Finset.card_image_le).trans hs

omit [FiniteDimensional ℝ E] [Nonempty W] in
include hu hb hv in
theorem diameter (x y : W) : polarDist v u x y ≤ 2*B := by
  exact (row_cap v hb.le hv _).trans
    ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu x) (hu y))) hb.le).trans_eq
      (by ring))

def polarSpace (hb : 0 < B) (hv : ∀ i, ‖v i‖ ≤ B) (hu : ∀ x, ‖u x‖ ≤ 1) : Space W where
  d := polarDist v u
  self _ := by simp [polarDist,rowNorm]; rfl
  symm x y := by
    unfold polarDist rowNorm
    rw [← neg_sub (u x) (u y)]
    simp only [inner_neg_right]
    exact (norm_neg _).symm
  tri x y z := by
    have h := row_sub v (u x-u y) (u z-u y)
    rw [sub_sub_sub_cancel_right] at h
    have e : rowNorm v (u z-u y) = rowNorm v (u y-u z) := by
      unfold rowNorm
      rw [← neg_sub (u z) (u y)]
      simp only [inner_neg_right]
      exact (norm_neg _).symm
    rw [e] at h
    exact h
  nets r hr := by
    rcases le_or_gt r (2*B) with h|h
    · exact (polar_mesh v u hb hv hu hr h).imp fun _ t => t.1
    let x := Classical.arbitrary W
    exact ⟨{x},fun y => ⟨x,by simp,(diameter v u hb hv hu y x).trans h.le⟩⟩

theorem fine {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2*B) :
    (polarSpace v u hb hv hu).H r ≤ √(24*B*((finrank ℝ E:ℝ)+1)) * r^(-(1/2:ℝ)) := by
  let D := polarSpace v u hb hv hu
  obtain ⟨s,hs,hc⟩ := polar_mesh v u hb hv hu hr hr'
  have hn := D.number_le hs
  have hl := log_le_log (by exact_mod_cast D.number_pos hr : (0:ℝ) < D.number r)
    ((show (D.number r:ℝ) ≤ s.card by exact_mod_cast hn).trans hc)
  rw [log_pow] at hl
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 24*B/r))
    (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))
  rw [Space.H,if_pos hr, rpow_neg hr.le,← sqrt_eq_rpow,← div_eq_mul_inv,
    ← Real.sqrt_div (by positivity)]
  apply sqrt_le_sqrt
  change log (D.number r) ≤ _
  refine hl.trans (h.trans ?_)
  rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add]
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) hr.le

theorem above {r : ℝ} (hr : 2*B < r) : (polarSpace v u hb hv hu).H r = 0 := by
  have hp : 0 < r := by linarith
  let D := polarSpace v u hb hv hu
  let x := Classical.arbitrary W
  have h : Covers D.d r {x} := fun y => ⟨x,by simp,(diameter v u hb hv hu y x).trans hr.le⟩
  have hc := D.number_le h
  rw [Finset.card_singleton] at hc
  change D.H r = 0
  rw [Space.H, if_pos hp, le_antisymm hc (D.number_pos hp), Nat.cast_one,log_one,sqrt_zero]

variable [Nonempty I] [MeasurableSpace E] [BorelSpace E]

theorem coarse {r : ℝ} (hr : 0 < r) :
    (polarSpace v u hb hv hu).H r ≤ (8*B*√(2*log (2*Fintype.card I))) * r⁻¹ := by
  have h := dual (polarSpace v u hb hv hu) u hu (row_continuous v) (fun _ => norm_nonneg _)
    (row_sub v) (row_smul v) hb.le (row_cap v hb.le hv) (fun _ _ => rfl) hr
  rw [Space.H,if_pos hr,← div_eq_mul_inv,le_div_iff₀ hr,mul_comm]
  exact h.trans ((mul_le_mul_of_nonneg_left (maximum v hb hv) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by ring))

end Papers.SingleIndex.Gaussian
