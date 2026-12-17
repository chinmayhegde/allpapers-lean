import Papers.MatrixQueries.Combined
import Papers.MatrixQueries.Rates

open Real Finset MeasureTheory Papers.Graph.Normal
open scoped ENNReal
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
  {t l T : ℕ} {ε δ : ℝ}

/-- Corrected Theorem 1. At most δ total failure, expressed by a
measurable upper bound on conditional failure given the Gaussian tables.
The target matrix enters only through the right and left queries. -/
theorem theorem1 (A : I → V → ℝ) (B : J → I → V → ℝ) (P : Finset J)
    (j₀ best : J) (hb : best ∈ P) (h₀ : j₀ ∈ P)
    (opt : ∀ j ∈ P, error (A-B best) ≤ error (A-B j))
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 0 < δ) (hd : δ ≤ 1)
    (ht : 0 < t) (hs : log P.card < (t:ℝ)^2)
    (hT : 0 < T) (size : 1000000*log (1/(δ/2)) ≤ T)
    (hl : 0 < l) (validation : let R := Grid.top ε (6*P.card)
      32*log (4*((R+1:ℕ):ℝ)/(δ/4))/(ε/24)^2 ≤ l) :
    letI : NeZero (t^2) := ⟨by positivity⟩
    let R := Grid.top ε (6*P.card)
    let L := logs (t^2) t (δ/(4*((R+1:ℕ):ℝ)))
    let m := leftCount t L (ε/24)
    let n := rightCount L (ε/24)
    let q := sampleCount t L
    let init := start A B (P := P) ⟨_,h₀⟩ hT
    (m:ℝ)+t*n ≤ 192*t*L/((ε/24)/16)^2+1+t ∧
    ∃ f : (Fin T → Fin 2 → V → ℝ) → ℝ≥0∞, Measurable f ∧
      (∀ g, ENNReal.ofReal (prob (fun p : Tape J I V (t^2) n q m t × (Fin l → V → Bool) =>
        ¬acceptable P (residuals A B) ε (error (A-B best))
          (relative A B P j₀ ε (init g) p.1 p.2))) ≤ f g) ∧
      (∫⁻ g, f g ∂Measure.pi (fun _ : Fin T => iid V 2)) ≤ ENNReal.ofReal δ := by
  letI : NeZero (t^2) := ⟨by positivity⟩
  intro R L m n q init
  let z : ℝ := ↑(R+1)
  let p := δ/(4*z)
  have hz : 1 ≤ z := by unfold z; exact_mod_cast (show 1 ≤ R+1 by omega)
  have zp : 0 < z := by linarith
  have pp : 0 < p := by unfold p; positivity
  have up : p ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*z)).mpr (by linarith)
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tr : (1:ℝ) ≤ ↑(t^2:ℕ) := by exact_mod_cast (show 1 ≤ t^2 from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have low : 1 ≤ L := by
    change 1 ≤ logs (t^2) t p
    unfold logs
    have a := log_nonneg (by rw [le_div_iff₀ pp]; linarith : 1 ≤ 16/p)
    linarith [log_nonneg tp,log_nonneg tr,log_nonneg (by linarith : 1 ≤ (↑(t^2:ℕ):ℝ)+1)]
  have large : log P.card ≤ ↑(t^2:ℕ)*logs (t^2) t p := by
    rw [Nat.cast_pow]
    exact hs.le.trans (le_mul_of_one_le_right (by positivity) low)
  obtain ⟨small,dpos,mp,np,qp,risk,work⟩ := optimized
    (card_pos.mpr (show P.Nonempty from ⟨_,hb⟩)) (by positivity : 0 < ε/24) pp up ht hs large
  refine ⟨work,total _ _ hp (conditional A B P j₀ best hb h₀ opt he hu dpos mp np qp hl
    small hT hp size ?_)⟩
  have test := risk_budget (by positivity : 0 < ε/24) (by positivity : 0 < δ/4) zp
    (n := l) validation
  change riskSum P.card (t^2) n q m t (divisor t) (ε/24) < p at risk
  have pz : z*p = δ/4 := by unfold p; field_simp; ring
  change z*(riskSum P.card (t^2) n q m t (divisor t) (ε/24) + 2*Sign.risk l (ε/24)) ≤ δ/2
  linarith only [test,mul_lt_mul_of_pos_left risk zp,pz]

end
end Papers.MatrixQueries.Sign.Adaptive
