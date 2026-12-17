import Papers.SingleIndex.Products

open Set MeasureTheory Real Filter
noncomputable section
namespace Papers.SingleIndex.Space
variable {T U : Type} [Nonempty T] (D : Space U)

/-- Pulling back a cover may move a center outside the image. Recenter on
an arbitrary index in each occupied cell and double the radius. -/
theorem recenter (v : T → U) {r : ℝ} (hr : 0 < r) :
    ∃ s, Covers (fun x y => D.d (v x) (v y)) r s ∧ s.card ≤ D.number (r/2) := by
  classical
  obtain ⟨c,hc,ec⟩ := D.minimal (r := r/2) (by positivity)
  let f (u : U) := Classical.epsilon (fun x => D.d (v x) u ≤ r/2)
  refine ⟨c.image f, ?_, Finset.card_image_le.trans ec.le⟩
  intro x
  obtain ⟨u,hu,hx⟩ := hc (v x)
  have h : D.d (v (f u)) u ≤ r/2 :=
    Classical.epsilon_spec (p := fun y => D.d (v y) u ≤ r/2) ⟨x,hx⟩
  exact ⟨f u, Finset.mem_image.mpr ⟨u,hu,rfl⟩,
    (D.tri _ u _).trans (by rw [D.symm u (v (f u))]; linarith)⟩

def pull (v : T → U) : Space T where
  d x y := D.d (v x) (v y)
  self _ := D.self _
  symm _ _ := D.symm _ _
  tri _ _ _ := D.tri _ _ _
  nets _ hr := (D.recenter v hr).imp (fun _ h => h.1)

theorem pull_number (v : T → U) {r : ℝ} (hr : 0 < r) :
    (D.pull v).number r ≤ D.number (r/2) := by
  obtain ⟨s,hc,hs⟩ := D.recenter v hr
  exact ((D.pull v).number_le hc).trans hs

theorem pull_bound (v : T → U) (hi : Integrable D.H) :
    Integrable (D.pull v).H ∧ (D.pull v).J ≤ 2*D.J := by
  have h (r : ℝ) : (D.pull v).H r ≤ D.H (r/2) := by
    by_cases hr : 0 < r
    · rw [H,H, if_pos hr, if_pos (by positivity : 0 < r/2)]
      exact sqrt_le_sqrt (log_le_log (by exact_mod_cast (D.pull v).number_pos hr)
        (by exact_mod_cast D.pull_number v hr))
    rw [H, if_neg hr]
    exact D.H_nonneg _
  have hp := hi.comp_div (by norm_num : (2:ℝ) ≠ 0)
  have hi' : Integrable (D.pull v).H := hp.mono' (D.pull v).H_meas.aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((D.pull v).H_nonneg r)]
      exact h r)
  refine ⟨hi', (integral_mono hi' hp h).trans_eq ?_⟩
  rw [Measure.integral_comp_div,abs_of_pos (by norm_num : (0:ℝ)<2),smul_eq_mul]
  rfl

variable (T) [Fintype T] [DecidableEq T]

def discrete : Space T where
  d x y := if x = y then 0 else 1
  self _ := by simp
  symm _ _ := by simp [eq_comm]
  tri x y z := by split_ifs <;> simp_all
  nets _ hr := ⟨Finset.univ, fun x => ⟨x,Finset.mem_univ _, by simpa using hr.le⟩⟩

theorem discrete_bound : Integrable (discrete T).H ∧ (discrete T).J ≤ √(log (Fintype.card T)) := by
  let B := √(log (Fintype.card T))
  let g := (Ioc (0:ℝ) 1).indicator (fun _ => B)
  have hg : Integrable g :=
    (integrableOn_const.mpr (Or.inr (by simp))).integrable_indicator measurableSet_Ioc
  have h (r : ℝ) : (discrete T).H r ≤ g r := by
    by_cases hr : 0 < r
    · rw [H,if_pos hr]
      rcases le_or_gt r 1 with h|h
      · have hc : Covers (discrete T).d r Finset.univ :=
          fun x => ⟨x,Finset.mem_univ _,by rw [self]; exact hr.le⟩
        have hn := (discrete T).number_le hc
        rw [Finset.card_univ] at hn
        unfold g
        rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from ⟨hr,h⟩)]
        exact sqrt_le_sqrt (log_le_log (by exact_mod_cast (discrete T).number_pos hr)
          (by exact_mod_cast hn))
      obtain ⟨x⟩ := ‹Nonempty T›
      have hc : Covers (discrete T).d r {x} := by
        intro y
        exact ⟨x,by simp,by change (if y=x then (0:ℝ) else 1) ≤ r; split <;> linarith⟩
      have hn := (discrete T).number_le hc
      rw [Finset.card_singleton] at hn
      unfold g
      rw [le_antisymm hn ((discrete T).number_pos hr),Nat.cast_one,log_one,sqrt_zero,
        indicator_of_not_mem (show r ∉ Ioc (0:ℝ) 1 from fun h' => not_le.mpr h h'.2)]
    unfold g
    rw [H,if_neg hr, indicator_of_not_mem (show r ∉ Ioc (0:ℝ) 1 from fun h => hr h.1)]
  have hi : Integrable (discrete T).H := hg.mono' (discrete T).H_meas.aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((discrete T).H_nonneg r)]
      exact h r)
  refine ⟨hi, (integral_mono hi hg h).trans_eq ?_⟩
  unfold g
  rw [integral_indicator measurableSet_Ioc, setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,
    sub_zero,one_smul]

end Papers.SingleIndex.Space
