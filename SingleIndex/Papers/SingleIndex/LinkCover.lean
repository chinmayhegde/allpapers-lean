import Papers.SingleIndex.LogLinks
import Papers.SingleIndex.Restrictions
import Papers.SingleIndex.Joint

open Real MeasureTheory
noncomputable section
namespace Papers.SingleIndex.LogLinks
open Process
variable {L C a η : ℝ} (ha : 0 < a) (hL : 0 < L) (hC : 0 < C)

theorem both_bound : Integrable both.H ∧ both.J ≤ 8 * √10 := by
  obtain ⟨h,b⟩ := Link.integral_bound
  obtain ⟨i,c⟩ := Link.metric.lemma17 Link.metric h h
  exact ⟨i,by unfold both; linarith⟩

theorem count {T : Type} [Nonempty T] (v : T → Link × Link) {r : ℝ} (hr : 0 < r) :
    log ((both.pull v).number r) ≤ 80/r := by
  obtain ⟨s,hs,hc⟩ := Link.metric.pairCover Link.metric (r := r/2) (by positivity)
  have h := (both.pull_number v hr).trans ((both.number_le hs).trans hc)
  have hn : 0 < Link.metric.number (r/2/2) := Link.metric.number_pos (by positivity)
  have h' : (((both.pull v).number r) : ℝ) ≤
      (Link.metric.number (r/2/2) : ℝ) * Link.metric.number (r/2/2) := by exact_mod_cast h
  refine (log_le_log (by exact_mod_cast (both.pull v).number_pos hr) h').trans ?_
  rw [log_mul (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')]
  have hl := Link.lemma28 (ε := r/2/2) (by positivity)
  rw [show 10/(r/2/2) = 40/r by ring] at hl
  simp only [div_eq_mul_inv] at hl ⊢
  linarith

variable {E I W : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty W]
    (D : Design I E W)

def profile (a : ℝ) := vec (fun i => D.M + a / D.q i)

include ha hL hC in
theorem row_error (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1))
    (f g : FunctionClass L) (i : I) :
    |D.errors f g i| ≤ (2*L*C * both.d (image ha hL hC f) (image ha hL hC g)) * profile D a i := by
  obtain ⟨w⟩ := ‹Nonempty W›
  have hn := (abs_nonneg _).trans (D.error_le hL.le f g w i)
  rw [abs_of_nonneg hn, Design.errors,vec_apply,profile,vec_apply]
  have hp := D.pos i
  have hd := both.nonneg (image ha hL hC f) (image ha hL hC g)
  have hM := D.nonneg
  apply ciSup_le
  intro x
  split
  · next hx =>
      refine (div_le_div_of_nonneg_right (recover ha hL hC f g (hx.trans (window i))) hp.le).trans ?_
      apply (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hx)
          (by positivity : 0 ≤ 2*L*C)) hd) hp.le).trans
      exact le_of_eq (by field_simp; ring)
  positivity

include ha hL hC in
theorem envelope (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1))
    (f g : FunctionClass L) :
    ‖D.errors f g‖ ≤ 2*L*C*both.d (image ha hL hC f) (image ha hL hC g)*‖profile D a‖ := by
  have hd := both.nonneg (image ha hL hC f) (image ha hL hC g)
  exact factor (by positivity) (fun i => (row_error ha hL hC D window f g i).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

include ha hL hC in
/-- Deterministic part of Lemma 24, with internal centers. Taking r =
η/(2C) incurs a logarithmic, rather than polynomial, cutoff cost. -/
theorem internal_net (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1)) (heta : 0 < η) :
    ∃ s : Finset (FunctionClass L), s.Nonempty ∧ log (s.card:ℝ) ≤ 160*C/η ∧
      ∀ f : FunctionClass L, ∃ g ∈ s, ‖D.errors f g‖ ≤ L*η*‖profile D a‖ := by
  let z : FunctionClass L := ⟨fun _ => 0,rfl,by
    intro x y; rw [sub_zero,abs_zero]; positivity⟩
  letI : Nonempty (FunctionClass L) := ⟨z⟩
  let r := η/(2*C)
  have hr : 0 < r := by unfold r; positivity
  let v := image ha hL hC
  obtain ⟨s,hs,es⟩ := (both.pull v).minimal hr
  obtain ⟨g,hg,_⟩ := hs z
  refine ⟨s,⟨g,hg⟩,?_,fun f => ?_⟩
  · rw [es]
    exact (count v hr).trans_eq (by unfold r; field_simp; ring)
  obtain ⟨u,hu,hd⟩ := hs f
  refine ⟨u,hu,(envelope ha hL hC D window f u).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*L*C)).trans_eq
    (by unfold r; field_simp; ring)

include ha hL hC in
theorem large_error (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1)) (S : Finset I)
    (cut : ∀ i ∉ S, a ≤ D.q i * D.M) (f g : FunctionClass L) :
    D.G S f g ≤ 2*L*C * both.d (image ha hL hC f) (image ha hL hC g) * (2*D.M) := by
  classical
  have hd := both.nonneg (image ha hL hC f) (image ha hL hC g)
  have hM := D.nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [if_pos hi,norm_zero]
    positivity
  simp only [if_neg hi,Real.norm_eq_abs]
  refine (row_error ha hL hC D window f g i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [profile,vec_apply]
  linarith [(div_le_iff₀ (D.pos i)).mpr (show a ≤ D.M * D.q i by rw [mul_comm]; exact cut i hi)]

end Papers.SingleIndex.LogLinks
