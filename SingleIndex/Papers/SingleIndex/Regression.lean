import Papers.SingleIndex.JointEmbedding
import Papers.Learner

/-! Regularized empirical risk minimization, with no finiteness condition
on the search domain. We only need optimality against one comparator. -/
open Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex.Rows
open Sampling Learner Symmetry Process

variable {I E H : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Rows I E) {m : ℕ} {L ε δ : ℝ}

def out (f : FunctionClass L) (x : E) (i : I) := f.f (X.q i * ⟪X.v i,x⟫)

theorem loss_eq (f g : FunctionClass L) (x z : E) (i : I) :
    (X.out f x i - X.out g z i)^2 / X.p i = (X.pred f x i - X.pred g z i)^2 := by
  unfold pred out
  rw [← sub_div,div_pow,q,sq_sqrt (X.pn i)]

theorem compare_loss {T : Type} (w : T → E) (f g : FunctionClass L)
    (t : T × T) (s : Sample m I) :
    |total (X.loss w f g) s t / m - ∑ i, X.p i * X.loss w f g t i| =
      |sketch X.p s (X.out f (w t.1)) (X.out g (w t.2)) -
        cost (X.out f (w t.1)) (X.out g (w t.2))| := by
  simp only [total,loss,← loss_eq,sketch,estimate,cost,mul_div_cancel₀ _ (X.pos _).ne']

def risk (m : ℕ) (F : H → I → ℝ) (w : H → E) (y : I → ℝ) (u : H)
    (v : Sample m I → H) (ε : ℝ) :=
  ∑ s, if 10002*cost (F u) y + 6*ε*‖w u‖^2 < cost (F (v s)) y then mass X.p s else 0

def localFailure (m : ℕ) (F : H → I → ℝ) (w : H → E) (u : H) (R ε : ℝ) :=
  ∑ s : Sample m I, if ∃ t, ‖w t‖ ≤ R ∧ ‖w u‖ ≤ R ∧
      ε*R^2 < |sketch X.p s (F t) (F u) - cost (F t) (F u)| then mass X.p s else 0

/-- Localize with a deterministic radius based on the comparator. The
case of zero cost and zero comparator is handled separately. -/
theorem regularized [NeZero m] (F : H → I → ℝ) (w : H → E) (y : I → ℝ)
    (u : H) (v : Sample m I → H) (he : 0 < ε) (zero : ∀ t, w t = 0 → F t = 0)
    (opt : ∀ s, sketch X.p s (F (v s)) y + ε*‖w (v s)‖^2 ≤
      sketch X.p s (F u) y + ε*‖w u‖^2)
    (emb : ∀ R : ℝ, 0 < R → X.localFailure m F w u R ε ≤ δ) :
    X.risk m F w y u v ε ≤ 1/1000 + δ := by
  let a := 1000*cost (F u) y + ε*‖w u‖^2
  have hc : 0 ≤ cost (F u) y := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  let R := if a = 0 then 1 else √(a/ε)
  have hR : 0 < R := by
    unfold R
    split
    · norm_num
    next h => exact sqrt_pos.mpr (div_pos (lt_of_le_of_ne ha (Ne.symm h)) he)
  have cmp := Sampling.markov X.p (fun i => (F u i-y i)^2) (Nat.pos_of_ne_zero (NeZero.ne m))
    X.pn X.prob (fun _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add cmp (emb R hR))
  rw [risk,localFailure,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have hn := X.mn s
  split_ifs with hb bad ev ev <;> try linarith only [hn]
  exfalso
  have h₀ : sketch X.p s (F u) y ≤ 1000*cost (F u) y := le_of_not_gt bad
  have h₁ : 0 ≤ sketch X.p s (F (v s)) y :=
    div_nonneg (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (X.pn _)) (by positivity)
  have hv : ε*‖w (v s)‖^2 ≤ a := by unfold a; linarith only [opt s,h₀,h₁]
  have hu : ε*‖w u‖^2 ≤ a := by unfold a; linarith only [hc]
  have h₂ : cost (F (v s)) (F u) ≤ sketch X.p s (F (v s)) (F u) + a := by
    by_cases h : a = 0
    · have z (t : H) (ht : ε*‖w t‖^2 ≤ a) : F t = 0 := by
        apply zero
        apply norm_eq_zero.mp
        by_contra hn'
        have h' := mul_pos he (sq_pos_of_ne_zero hn')
        linarith
      simp [z _ hv,z _ hu,h,sketch,estimate,cost]
    have eq : ε*R^2 = a := by
      rw [show R = √(a/ε) from if_neg h,sq_sqrt (by positivity),mul_div_cancel₀ _ he.ne']
    have bound (t : H) (ht : ε*‖w t‖^2 ≤ a) : ‖w t‖ ≤ R :=
      (sq_le_sq₀ (norm_nonneg _) hR.le).mp (le_of_mul_le_mul_left (ht.trans_eq eq.symm) he)
    have h' := le_of_not_gt fun he' => ev ⟨v s,bound _ hv,bound _ hu,he'⟩
    linarith only [(abs_le.mp h').1,eq]
  have hy : cost y (F u) = cost (F u) y := sum_congr rfl fun i _ => by ring
  unfold a at h₂
  linarith only [hb,h₂,h₀,opt s,hy,tri (F (v s)) y (F u),stri X.pn s (F (v s)) (F u) y,
    mul_nonneg he.le (sq_nonneg ‖w (v s)‖)]

abbrev BallAt (E : Type) [NormedAddCommGroup E] (R : ℝ) := {x : E // ‖x‖ ≤ R}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero m]

/-- Fixed-link ERM with the explicit sample condition from fixed_embedding. -/
theorem fixed_erm (f : FunctionClass L) (y : I → ℝ) (u : E) (v : Sample m I → E)
    (hL : 0 < L) (he : 0 < ε)
    (hb : 2*X.K m*L^2*(√(m:ℝ) + 2*X.K m) ≤ δ*m*ε)
    (opt : ∀ s, sketch X.p s (X.out f (v s)) y + ε*‖v s‖^2 ≤
      sketch X.p s (X.out f u) y + ε*‖u‖^2) :
    X.risk m (X.out f) id y u v ε ≤ 1/1000 + δ := by
  refine X.regularized (X.out f) id y u v he (fun t ht => by
    change t = 0 at ht; subst t; ext; simp [out,f.zero]) opt ?_
  intro R hR
  letI : Nonempty (BallAt E R) := ⟨0,by simpa using hR.le⟩
  let w : BallAt E R → E := Subtype.val
  refine le_trans ?_ (X.fixed_embedding w (fun x => x.property) hR hL f he hb)
  unfold localFailure Symmetry.failure
  apply sum_le_sum
  intro s _
  split
  · next h =>
      obtain ⟨x,hx,hu,he'⟩ := h
      refine le_of_eq (if_pos ?_).symm
      exact ⟨(⟨x,hx⟩,⟨u,hu⟩),by rw [compare_loss]; exact he'⟩
  split <;> first | exact X.mn s | exact le_rfl

/-- Joint ERM over arbitrary link and weight pairs. This includes the
choice H = FunctionClass L × E with its two projections. -/
theorem joint_erm (f : H → FunctionClass L) (w : H → E) (y : I → ℝ)
    (u : H) (v : Sample m I → H) (hL : 0 < L) (he : 0 < ε)
    (window : ∀ i, X.q i * X.b ≤ 1) {r η : ℝ} (hr : 0 < r) (heta : 0 < η)
    (hb : 2*L^2*X.budget m r η ≤ δ*m*ε)
    (opt : ∀ s, sketch X.p s (X.out (f (v s)) (w (v s))) y + ε*‖w (v s)‖^2 ≤
      sketch X.p s (X.out (f u) (w u)) y + ε*‖w u‖^2) :
    X.risk m (fun t => X.out (f t) (w t)) w y u v ε ≤ 1/1000 + δ := by
  refine X.regularized (fun t => X.out (f t) (w t)) w y u v he (fun t ht => by ext; simp [out,ht,(f t).zero]) opt ?_
  intro R hR
  letI : Nonempty (BallAt E R) := ⟨0,by simpa using hR.le⟩
  let a : BallAt E R → E := Subtype.val
  refine le_trans ?_ (X.joint_embedding a (fun x => x.property) hR hL window hr heta he hb)
  unfold localFailure Symmetry.failure
  apply sum_le_sum
  intro s _
  split
  · next h =>
      obtain ⟨x,hx,hu,he'⟩ := h
      refine le_of_eq (if_pos ?_).symm
      refine ⟨((f x,f u),⟨w x,hx⟩,⟨w u,hu⟩),?_⟩
      exact he'.trans_eq (X.compare_loss a (f x) (f u) (⟨w x,hx⟩,⟨w u,hu⟩) s).symm
  split <;> first | exact X.mn s | exact le_rfl

end Papers.SingleIndex.Rows
