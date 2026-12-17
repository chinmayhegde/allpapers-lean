import Papers.MatrixQueries.Relative
import Papers.MatrixQueries.Amplify

open Real Finset MeasureTheory Papers.Graph Papers.Graph.Normal
open scoped ENNReal
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
  {n m t r q d l T : ℕ} [NeZero r] {ε δ : ℝ}

def vec (A : I → V → ℝ) (i : I) : Vec V := (WithLp.equiv 2 _).symm (A i)

theorem bridge (A : I → V → ℝ) : √(frob (vec A)) = error A := by
  unfold frob
  simp_rw [PiLp.norm_sq_eq_of_L2]
  simp [vec,error,mass,energy,Real.norm_eq_abs]

/-- Two columns of right products suffice for each Gaussian trial. -/
theorem coarse_access (A B : I → V → ℝ) (g : Fin 2 → V → ℝ) :
    score g (vec (A-B)) = frob (fun i => matrix g (vec A i) - matrix g (vec B i)) := by
  have eq (i) : vec (A-B) i = vec A i - vec B i := rfl
  simp only [score,eq,map_sub]

def start (A : I → V → ℝ) (B : J → I → V → ℝ) {P : Finset J} (hp : P.Nonempty)
    (ht : 0 < T) (g : Fin T → Fin 2 → V → ℝ) :=
  median ht fun i => Coarse.trial (fun j => vec (A-B j)) hp (g i)

/-- All Gaussian outcomes except a set of outer measure δ/2 give
conditional failure probability at most δ/2 for the remaining independent
sign and representative draws. The envelope below also bounds the total. -/
theorem conditional (A : I → V → ℝ) (B : J → I → V → ℝ) (P : Finset J)
    (j₀ best : J) (hb : best ∈ P) (h₀ : j₀ ∈ P)
    (opt : ∀ j ∈ P, error (A-B best) ≤ error (A-B j))
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (hl : 0 < l) (small : P.card < d^t) (ht : 0 < T)
    (hp : 0 < δ) (size : 1000000*log (1/(δ/2)) ≤ T)
    (budget : let R := Grid.top ε (6*P.card)
              ((R+1:ℕ):ℝ)*(riskSum P.card r n q m t d (ε/24) + 2*risk l (ε/24)) ≤ δ/2) :
    let init := start A B (P := P) ⟨_,h₀⟩ ht
    Measure.pi (fun _ : Fin T => iid V 2) {g |
      δ/2 < prob (fun p : Tape J I V r n q m t × (Fin l → V → Bool) =>
        ¬acceptable P (residuals A B) ε (error (A-B best)) (relative A B P j₀ ε (init g) p.1 p.2))}
      ≤ ENNReal.ofReal (δ/2) := by
  intro init
  have ne : P.Nonempty := ⟨_,h₀⟩
  let C := fun j => vec (A-B j)
  have eq : P.inf' ne (fun j => √(frob (C j))) = error (A-B best) := by
    simp only [C,bridge]
    exact le_antisymm (inf'_le _ hb) (le_inf' ne _ opt)
  have c := Coarse.claim4 C ne ht (by positivity : 0 < δ/2) size
  dsimp only at c
  rw [eq] at c
  refine le_trans ?_ c
  apply measure_mono
  intro g bad h
  exact not_lt_of_ge ((relative_bound A B P j₀ best hb h₀ he hu hd hm hn hq hl small
    (M := init g) h.1 h.2).trans budget) bad

/-- Even if only an outer bound on the exceptional set is supplied,
the conditional risk has a measurable majorant of integral at most δ. -/
theorem total {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fail : Ω → α → Prop)
    (hp : 0 < δ) (h : μ {g | δ/2 < prob (fail g)} ≤ ENNReal.ofReal (δ/2)) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ g, ENNReal.ofReal (prob (fail g)) ≤ f g) ∧
      (∫⁻ g, f g ∂μ) ≤ ENNReal.ofReal δ := by
  let E := {g | δ/2 < prob (fail g)}
  let U := toMeasurable μ E
  have hu : MeasurableSet U := measurableSet_toMeasurable μ E
  refine ⟨fun g => ENNReal.ofReal (δ/2) + U.indicator (fun _ => (1:ℝ≥0∞)) g,
    measurable_const.add (measurable_const.indicator hu),?_,?_⟩
  · intro g
    by_cases hg : g ∈ E
    · dsimp only
      rw [Set.indicator_of_mem (show g ∈ U from subset_toMeasurable μ E hg)]
      have a : prob (fail g) ≤ 1 := by
        refine le_trans ?_ (av_const (α := α) 1).le
        apply av_mono
        intro x; unfold bit; split <;> norm_num
      exact (ENNReal.ofReal_le_ofReal a).trans (by simp)
    · exact le_add_right (ENNReal.ofReal_le_ofReal (le_of_not_gt hg))
  · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_indicator hu,setLIntegral_const,one_mul]
    have b : μ U ≤ ENNReal.ofReal (δ/2) := by rwa [show μ U = μ E from measure_toMeasurable E]
    refine (add_le_add_left b _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end
end Papers.MatrixQueries.Sign.Adaptive
