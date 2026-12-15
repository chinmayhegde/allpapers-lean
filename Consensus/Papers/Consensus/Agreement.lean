import Papers.Consensus.Mixing

/-! Agreement is orthogonal projection onto the stationary subspace.
For a doubly stochastic connected network this is the consensus subspace. -/
open Finset Filter
open scoped InnerProductSpace Topology
namespace Papers.Consensus
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype Ω] {P : E →ₗ[ℝ] E}

noncomputable def deviation (P : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  let W := LinearMap.ker (1-P)
  1-W.subtype.comp W.orthogonalProjection.toLinearMap

theorem deviation_bound (P : E →ₗ[ℝ] E) (x : E) : ‖deviation P x‖ ≤ ‖x‖ := by
  let W := LinearMap.ker (1-P)
  let y := (W.orthogonalProjection x : E)
  have h : ⟪x-y,y⟫_ℝ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero x _ (W.orthogonalProjection x).property
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [sub_add_cancel] at he
  change ‖x-y‖ ≤ ‖x‖
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖y‖]) (norm_nonneg _)

theorem Mixing.commute (h : Mixing P) (x : E) :
    deviation P (P x) = P (deviation P x) := by
  let W := LinearMap.ker (1-P)
  have hv (z : W) : P z = z := by
    have he : z.val-P z = 0 := z.property
    exact (sub_eq_zero.mp he).symm
  have he : W.orthogonalProjection (P x) = W.orthogonalProjection x := by
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_orthogonalProjection]
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_sub_right,← h.symm,show P u = u from hv ⟨u,hu⟩,sub_self]
  change P x - ↑(W.orthogonalProjection (P x)) = P (x - ↑(W.orthogonalProjection x))
  rw [he,map_sub,hv]

theorem Mixing.dev_gap (h : Mixing P) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖P (deviation P x)‖ ≤ q*‖deviation P x‖ := by
  let W := LinearMap.ker (1-P)
  have hr : ∀ v ∈ Wᗮ, ‖v‖ ≤ ‖P v‖ → v = 0 := by
    intro v hv he
    have hz : v-P v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [h.energy v,sq_nonneg ‖v-P v‖,pow_le_pow_left₀ (norm_nonneg _) he 2]))
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal W v).mp hv v hz)
  obtain ⟨q,hq,hl,hb⟩ := Kaczmarz.Hilbert.uniform_bound P _ hr
  exact ⟨q,hq,hl,fun x => hb _ (Submodule.sub_orthogonalProjection_mem_orthogonal x)⟩

noncomputable def distance (P : E →ₗ[ℝ] E) (p : Ω → ℝ) (x : ℕ → Ω → E) (n : ℕ) :=
  ∑ a, p a * ‖deviation P (x n a)‖

theorem agreement (h : Mixing P) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (x g : ℕ → Ω → E) (α : ℕ → ℝ) (ha : ∀ n, 0 ≤ α n)
    (step : ∀ n a, x (n+1) a = P (x n a) - α n • g n a)
    {L : ℝ} (grad : ∀ n, ∑ a, p a * ‖g n a‖ ≤ L) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    (∀ n, distance P p x (n+1) ≤ q * distance P p x n + α n*L) ∧
    (Tendsto α atTop (𝓝 0) → Tendsto (distance P p x) atTop (𝓝 0)) ∧
    ((∀ n, α n = α 0) → ∀ n, distance P p x n ≤
      q^n*distance P p x 0+(1-q^n)*(α 0*L/(1-q))) := by
  obtain ⟨q,hq,hl,gap⟩ := h.dev_gap
  have recu (n : ℕ) : distance P p x (n+1) ≤ q * distance P p x n + α n*L := by
    apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (grad n) (ha n)))
    rw [distance, distance, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    rw [step,map_sub,h.commute,map_smul]
    have hm := norm_sub_le (P (deviation P (x n a))) (α n • deviation P (g n a))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha n)] at hm
    have hb := hm.trans (add_le_add (gap _) (mul_le_mul_of_nonneg_left (deviation_bound P _) (ha n)))
    linarith only [mul_le_mul_of_nonneg_left hb (hp a)]
  refine ⟨q,hq,hl,recu,fun lim => ?_,fun const n => ?_⟩
  · exact prop2 _ (fun n => α n*L) hq hl (by simpa using lim.mul_const L)
      (fun _ => sum_nonneg fun a _ => mul_nonneg (hp a) (norm_nonneg _)) recu
  · exact iterate_bound (distance P p x) q _ hq (fun i => by
      rw [mul_div_cancel₀ _ (sub_pos.mpr hl).ne']
      simpa only [const i] using recu i) n
end Papers.Consensus
