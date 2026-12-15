import Papers.Core
open Filter Metric
open scoped Topology
namespace Papers.Kaczmarz

/-- The uniform gap away from the fixed set implies Lemmas 6 and 7
without any interchange of limits over the leaves. -/
theorem gap {E : Type} [NormedAddCommGroup E] [ProperSpace E] (F : E → E) (hc : Continuous F)
    (strict : ∀ x, ‖x‖ ≤ ‖F x‖ → F x = x) (z : ℕ → E)
    (b : ∀ i, ‖z i‖ ≤ 1) (h : Tendsto (fun i => ‖F (z i)‖) atTop (𝓝 1)) :
    Tendsto (fun i => z i-F (z i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let K := closedBall (0:E) 1 ∩ {x | ε ≤ ‖x-F x‖}
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.sub hc).norm)
  have mem (i : ℕ) (bad : ¬ dist (z i-F (z i)) 0 < ε) : z i ∈ K := by
    rw [dist_zero_right] at bad
    exact ⟨by simpa using b i,le_of_not_gt bad⟩
  by_cases ne : K.Nonempty
  · obtain ⟨v,⟨hv,hv'⟩,mx⟩ := compact.exists_isMaxOn ne hc.norm.continuousOn
    have lt : ‖F v‖ < 1 := by
      apply lt_of_not_ge
      intro a
      have eq := strict v ((show ‖v‖ ≤ 1 by simpa using hv).trans a)
      have q : ε ≤ ‖v-F v‖ := hv'
      rw [eq,sub_self,norm_zero] at q
      exact he.not_le q
    filter_upwards [h.eventually (lt_mem_nhds lt)] with i hi
    exact of_not_not fun bad => (not_le_of_gt (show ‖F v‖ < ‖F (z i)‖ from hi)) (mx (mem i bad))
  exact Eventually.of_forall fun i => of_not_not fun bad => ne ⟨_,mem i bad⟩

end Papers.Kaczmarz
