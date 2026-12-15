import Papers.Polyhedral
import Papers.Incoherent.Main
import Papers.Phase.Project
import Papers.Generative.PGD
import Papers.Regions
import Papers.GAN.Recovery
import Papers.Rate
open MeasureTheory Filter Module Papers.Graph Papers.Graph.Normal Papers.Embedding Papers.Regions
open scoped InnerProductSpace ENNReal Topology
namespace Papers.Generative
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem corollary1 (f : E → ℝ) (x w g : ℕ → E) (u gu : E) {α β ε γ Δ C : ℝ}
    (ha : 0 < α) (hab : α ≤ β) (hc : β < 2*α) (hg : ‖gu‖ ≤ γ) (he : 0 < ε)
    (diam : ∀ i, ‖x i-u‖ ≤ Δ) (small : γ*Δ ≤ C*ε)
    (step : ∀ i, β • (x i-w i) = g i)
    (proj : ∀ i, ‖x (i+1)-w i‖^2 ≤ ‖u-w i‖^2 + ε)
    (rss : ∀ i, f (x (i+1))-f (x i) ≤ ⟪x (i+1)-x i,g i⟫_ℝ + β/2*‖x (i+1)-x i‖^2)
    (rsc : ∀ i, ⟪u-x i,g i⟫_ℝ + α/2*‖u-x i‖^2 ≤ f u-f (x i))
    (rev : ∀ i, ⟪x i-u,gu⟫_ℝ + α/2*‖x i-u‖^2 ≤ f (x i)-f u) (n : ℕ)
    (budget : Real.log ((f (x 0)-f u)/ε) ≤ (n:ℝ)*(1-(β/α-1))) :
    f (x n) ≤ f u + (1+((β/α-1)*C+β/2)/(1-(β/α-1)))*ε := by
  let q := β/α-1
  have hq : 0 ≤ q := sub_nonneg.mpr ((one_le_div ha).mpr hab)
  have lt : q < 1 := by unfold q; rw [sub_lt_iff_lt_add,div_lt_iff₀ ha]; linarith
  have hl := sub_pos.mpr lt
  have hp := ha.trans_le hab
  have gg := (norm_nonneg _).trans hg
  have dd := (norm_nonneg _).trans (diam 0)
  have h := pgd_path f x w g u gu ha hab hc hg diam step proj rss rsc rev n
  have g0 := geometric_floor hq he budget
    (show 0 ≤ (q*(γ*Δ)+β/2*ε)/(1-q) by positivity)
  have m := div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left small hq) (β/2*ε)) hl.le
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  rw [add_mul,mul_assoc (_ - _) C]
  dsimp [q] at *
  linarith only [h,g0,m]

/-- Uniform PGD with an exact closed-range projection. A finite family of
linear pieces controls the entire trajectory, including data-dependent points. -/
theorem linear_prior [FiniteDimensional ℝ E] {V : Type} [Fintype V]
    {n N : ℕ} {g : E → Vec V} (pieces : Pieces g N)
    (cl : IsClosed (Set.range g)) (init : (0:Vec V) ∈ Set.range g)
    (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a < 1/3) :
    iid V n {r | ¬∀ x ∈ Set.range g, ∀ t : ℕ,
      (1-a)*‖GAN.run cl init (matrix r) (matrix r x) (1+a) t - x‖^2 ≤
        ((1+a)/(1-a)-1)^t * ‖matrix r x‖^2} ≤
      (N:ℝ≥0∞)^2 * risk n (2*finrank ℝ E) a := by
  apply le_trans _ (embed pieces hn ha (by linarith))
  apply measure_mono
  intro r bad ok
  apply bad
  intro x hx t
  have h := GAN.finite_error cl init (matrix r) (γ := 1-a) (β := 1+a)
    (by linarith) (by linarith) (by linarith) (τ := 0)
    (fun v hv w hw => by simpa only [add_zero] using (ok v hv w hw).1)
    (fun v hv w hw => (ok v hv w hw).2) x hx t
  simpa only [mul_zero,zero_div,add_zero] using h

/-- Theorem 1 for bias-free ReLU networks with a final linear readout.
The log of the number of pieces is at most k*d*log(width+1). -/
theorem relu_pgd [FiniteDimensional ℝ E] {V D : Type} [Fintype V] [Fintype D]
    {n d : ℕ} (A : E →ₗ[ℝ] (D → ℝ)) (W : ℕ → (D → ℝ) →ₗ[ℝ] (D → ℝ))
    (G : ℕ → E → D → ℝ) (start : G 0 = A)
    (step : ∀ i x, G (i+1) x = relu (W i (G i x))) (U : (D → ℝ) →ₗ[ℝ] Vec V)
    (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a < 1/3) :
    iid V n {r | ¬∀ x ∈ Set.range (fun x => U (G d x)), ∀ t : ℕ,
      (1-a)*‖GAN.run (Polyhedral.network A W G start step d U).closed
        (Polyhedral.network A W G start step d U).zero (matrix r) (matrix r x) (1+a) t - x‖^2 ≤
        ((1+a)/(1-a)-1)^t * ‖matrix r x‖^2} ≤
      (↑((Fintype.card D+1)^(finrank ℝ E*d) : ℕ) : ℝ≥0∞)^2 * risk n (2*finrank ℝ E) a := by
  classical
  exact linear_prior (output (deep A W G start step) U) (Polyhedral.network A W G start step d U).closed
        (Polyhedral.network A W G start step d U).zero hn ha hb

end Papers.Generative

open Papers.Phase
namespace Papers.Generative
variable {E V : Type} [Fintype V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : E → Vec V} {n N : ℕ} {x : Vec V}

/-- Theorem 4 with the target sign fixed. For a ReLU generator,
use Regions.deep followed by Regions.output. -/
theorem phase_noise (hn : 0 < n) (h : Pieces g N) (hx : x ∈ Set.range g) :
    iid V n {r | ¬Stable (matrix r) x (Set.range g)} ≤ N * price n (2*finrank ℝ E) := by
  obtain ⟨T,num,hT⟩ := h
  apply le_trans (stable_prob hn T LinearMap.range (fun A _ => A.finrank_range_le) ?_ hx)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by simp)
  rintro _ ⟨v,rfl⟩
  obtain ⟨A,ha,e⟩ := hT v
  exact ⟨A,ha,v,e⟩

/-- Theorem 3, oriented version. This avoids assuming that the negative
of every signal is in the generator's range. -/
theorem phase_pgd (hn : 0 < n) (h : Pieces g N)
    (cl : IsClosed (Set.range g)) (init : (0:Vec V) ∈ Set.range g) (hx : x ∈ Set.range g) :
    iid V n {r | ¬Contracts (projected cl init (matrix r) (magnitude (matrix r x)))
      x (Set.range g) 0.2} ≤ cost n (finrank ℝ E) N := by
  obtain ⟨T,num,hT⟩ := h
  apply le_trans (projected_prob hn T LinearMap.range (fun A _ => A.finrank_range_le)
    ?_ cl init hx) (cost_mono num)
  rintro _ ⟨v,rfl⟩
  obtain ⟨A,ha,e⟩ := hT v
  exact ⟨A,ha,v,e⟩

theorem phase_relu {D : Type} [Fintype D] {d : ℕ}
    (A : E →ₗ[ℝ] (D → ℝ)) (W : ℕ → (D → ℝ) →ₗ[ℝ] (D → ℝ))
    (G : ℕ → E → D → ℝ) (start : G 0 = A)
    (step : ∀ i x, G (i+1) x = relu (W i (G i x))) (U : (D → ℝ) →ₗ[ℝ] Vec V)
    (hn : 0 < n) (hx : x ∈ Set.range (fun z => U (G d z))) :
    let h := Polyhedral.network A W G start step d U
    iid V n {r | ¬Contracts (projected h.closed h.zero (matrix r) (magnitude (matrix r x)))
      x (Set.range (fun z => U (G d z))) 0.2} ≤
      cost n (finrank ℝ E) ((Fintype.card D+1)^(finrank ℝ E*d)) := by
  classical
  exact phase_pgd hn (output (deep A W G start step) U)
    (Polyhedral.network A W G start step d U).closed
    (Polyhedral.network A W G start step d U).zero hx
end Papers.Generative

open Papers.Incoherent
namespace Papers.Generative
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Theorem 5 with an explicit alternative contraction factor. Translate the
target components to zero. D and N are the current and next function gaps.
The reverse curvature bounds include a target-gradient allowance ξ. -/
theorem myopic (a b c d g w v : E) {α β μ ε ξ D N : ℝ} (ha : 0 < α) (hab : α ≤ β)
    (hm : 0 ≤ μ) (small : μ < 1)
    (ia : Inc μ a b) (ic : Inc μ c d) (im : Inc μ (c-a) (d-b))
    (wa : β • (a-w) = g) (wb : β • (b-v) = g)
    (pa : ‖c-w‖^2 ≤ ‖(0:E)-w‖^2+ε) (pb : ‖d-v‖^2 ≤ ‖(0:E)-v‖^2)
    (rss : N-D ≤ ⟪(c-a)+(d-b),g⟫_ℝ+β/2*‖(c-a)+(d-b)‖^2)
    (rsc : D+α/2*‖a+b‖^2 ≤ ⟪a+b,g⟫_ℝ)
    (old : α/2*‖a+b‖^2 ≤ D+ξ) (new : α/2*‖c+d‖^2 ≤ N+ξ) :
    (α*(1-μ)-2*β*μ)*N ≤ (β*(1+2*μ)-α*(1-μ))*(D+ξ)+2*β*μ*ξ+α*(1-μ)*β/2*ε := by
  have hp := ha.trans_le hab
  have p := projection hp.le wa pa
  have q := projection (ε := 0) hp.le wb (show ‖d-v‖^2 ≤ ‖(0:E)-v‖^2+0 by simpa using pb)
  simp only [zero_sub,norm_neg,inner_neg_left] at p q
  rw [inner_add_left] at rss rsc
  have aa := sq_triangle c 0 a
  have bb := sq_triangle d 0 b
  simp only [sub_zero,zero_sub,norm_neg] at aa bb
  have upper := (stable hm im).2
  have eq : 2*N ≤ β*((1+2*μ)*(‖a‖^2+‖b‖^2)+2*μ*(‖c‖^2+‖d‖^2)+ε) - α*‖a+b‖^2 := by
    linarith only [p,q,rss,rsc,mul_le_mul_of_nonneg_left upper hp.le,
      mul_le_mul_of_nonneg_left (add_le_add aa bb) (mul_nonneg hp.le hm)]
  have h := mul_pos ha (sub_pos.mpr small)
  have nn : 0 ≤ β*(1+2*μ)-α*(1-μ) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left eq h.le,
    mul_le_mul_of_nonneg_left (stable hm ia).1 (show 0 ≤ α*β*(1+2*μ) by positivity),
    mul_le_mul_of_nonneg_left (stable hm ic).1 (show 0 ≤ α*β*μ by positivity),
    mul_le_mul_of_nonneg_left old nn,mul_le_mul_of_nonneg_left new (mul_nonneg hp.le hm)]
end Papers.Generative
