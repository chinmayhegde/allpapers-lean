import Papers.Generative.Main
open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding Papers.Regions
open scoped ENNReal
namespace Papers.Untrained
noncomputable section
variable {D E J V : Type} [Fintype D] [Fintype J] [Fintype V]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- U σ(Z W₁) W₂. The first-layer weights and final coefficients
are arbitrary, including negative coefficients. -/
def decoder (Z : E →ₗ[ℝ] (D → ℝ)) (U : (D → ℝ) →ₗ[ℝ] Vec V)
    (w : J → E) (c : J → ℝ) := U (∑ j, c j • relu (Z (w j)))

variable (Z : E →ₗ[ℝ] (D → ℝ)) (U : (D → ℝ) →ₗ[ℝ] Vec V)
def prior : Set (Vec V) := {x | ∃ w : J → E, ∃ c, decoder Z U w c = x}

def branch [DecidableEq D] (p : J → patterns Z) : (J → E) →ₗ[ℝ] Vec V :=
  U.comp (∑ j, (mask (p j).val Z).comp (LinearMap.proj j))

omit [FiniteDimensional ℝ E] in
theorem cover [DecidableEq D] (x : Vec V) (hx : x ∈ prior (J := J) Z U) :
    ∃ p : J → patterns Z, x ∈ LinearMap.range (branch Z U p) := by
  obtain ⟨w,c,rfl⟩ := hx
  choose p hp eq using fun j => select Z (w j)
  refine ⟨fun j => ⟨p j,hp j⟩,fun j => c j • w j,?_⟩
  simp only [branch,decoder,LinearMap.comp_apply,LinearMap.sum_apply,
    LinearMap.proj_apply,map_smul,eq]

/-- Lemma 1 and Corollary 1. Pair two independently chosen activation
patterns before applying the Gaussian subspace theorem. -/
theorem decoder_rec {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    iid V n {r | ¬REC (matrix r) (prior (J := J) Z U) a} ≤
      (↑((Fintype.card D+1)^(finrank ℝ E * Fintype.card J) : ℕ) : ℝ≥0∞)^2 *
        risk n (2*(finrank ℝ E * Fintype.card J)) a := by
  classical
  let P := (Finset.univ : Finset (J → patterns Z))
  have size : P.card ≤ (Fintype.card D+1)^(finrank ℝ E * Fintype.card J) := by
    simp only [P,Finset.card_univ,Fintype.card_fun,Fintype.card_coe,pow_mul]
    exact Nat.pow_le_pow_left (count Z) _
  have dim (p : J → patterns Z) (_ : p ∈ P) :
      finrank ℝ (LinearMap.range (branch Z U p)) ≤ finrank ℝ E * Fintype.card J := by
    apply (branch Z U p).finrank_range_le.trans
    rw [finrank_pi_fintype]
    simp [mul_comm]
  apply le_trans (secants hn ha (by linarith) P (fun p => LinearMap.range (branch Z U p)) dim ?_)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by simp) (by exact_mod_cast size) _) (by simp)
  intro x hx
  obtain ⟨p,hp⟩ := cover Z U x hx (J := J)
  exact ⟨p,Finset.mem_univ _,hp⟩

/-- Explicit iteration budget for Theorem 1. -/
theorem log_steps {X : Set (Vec V)} (cl : IsClosed X) (init : (0:Vec V) ∈ X)
    {n : ℕ} (A : Vec V →ₗ[ℝ] Vec (Fin n)) {a ε : ℝ} (ha : 0 < a) (hb : a < 1/3)
    (he : 0 < ε) (recog : REC A X a) {x : Vec V} (hx : x ∈ X) {t : ℕ}
    (budget : Real.log (‖A x‖^2/((1-a)*ε^2)) ≤ t*(1-((1+a)/(1-a)-1))) :
    ‖GAN.run cl init A (A x) (1+a) t - x‖ ≤ ε := by
  have h := GAN.finite_error cl init A (γ := 1-a) (β := 1+a)
    (by linarith) (by linarith) (by linarith) (τ := 0)
    (fun v hv w hw => by simpa only [add_zero] using (recog v hv w hw).1)
    (fun v hv w hw => (recog v hv w hw).2) x hx t
  simp only [mul_zero,zero_div,add_zero] at h
  have pos : 0 < 1-a := by linarith
  have q : 0 ≤ (1+a)/(1-a)-1 := sub_nonneg.mpr ((one_le_div pos).mpr (by linarith))
  exact le_of_sq_le_sq (le_of_mul_le_mul_left
    (h.trans (geometric_budget q (by positivity) budget)) pos) he.le
end
end Papers.Untrained
