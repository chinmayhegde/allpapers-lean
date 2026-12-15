import Papers.Graph.Forest
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Papers.Graph
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def nextState (A : Vec ι →ₗ[ℝ] F) (choose cut : Vec ι → Finset ι) (y : F)
    (a : Finset ι × Vec ι) : Finset ι × Vec ι :=
  let p := LinearMap.adjoint A (y - A a.2)
  let z := a.2 + mask (a.1 ∪ boost choose p 100) p
  (cut z,mask (cut z) z)

def run (A : Vec ι →ₗ[ℝ] F) (choose cut : Vec ι → Finset ι) (y : F) :
    ℕ → Finset ι × Vec ι
  | 0 => (∅,0)
  | n+1 => nextState A choose cut y (run A choose cut y n)

theorem runStep (A : Vec ι →ₗ[ℝ] F) (choose cut : Vec ι → Finset ι) (y : F) (i : ℕ) :
    let a := run A choose cut y
    Step A choose cut y (a i).1 (a (i+1)).1 (a i).2 (a (i+1)).2 := by
  let z := run A choose cut y i
  let p := LinearMap.adjoint A (y-A z.2)
  exact ⟨p,z.2 + mask (z.1 ∪ boost choose p 100) p,
    fun v => LinearMap.adjoint_inner_left A v _,Or.inr rfl,rfl,rfl⟩

def iterations (R N : ℝ) := ⌈Real.log (R/N) / Real.log 2⌉₊

theorem stopTime {R N : ℝ} (hr : 0 ≤ R) (hn : 0 < N) :
    (1/2:ℝ)^iterations R N * R ≤ N := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,mul_zero]; exact hn.le
  have log2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h1 := (div_le_iff₀ log2).mp (Nat.le_ceil (Real.log (R/N) / Real.log 2))
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_log (div_pos h hn), Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at h2
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact (div_le_iff₀ hn).mp h2

variable {G : Network ι} {k g : ℕ} {B : ℝ}

theorem decoder (hk : 0 < k) (hp : 0 < B)
    (head : ∀ p : Vec ι, p ≠ 0 → HeadTask G (g+g) (k+5*k) (B+5*B) p)
    (tail : ∀ p : Vec ι, p ≠ 0 → Task G g k B p)
    (A : Vec ι →ₗ[ℝ] F) (x : Vec ι) (e : F) {S : Finset ι}
    (model : WGM G g k B S) (hx : x ∈ coord S)
    (rip : UnionRIP A (WGM G g k B) (Targets G g k B) (Heads G g k B))
    (he : 0 < ‖e‖) :
    let a := run A (headFn head) (tailFn tail) (A x+e) (iterations ‖x‖ ‖e‖)
    Targets G g k B a.1 ∧ a.1.card ≤ 5*(k+g) ∧ a.2 ∈ coord a.1 ∧
    ‖x-a.2‖ ≤ 441*‖e‖ := by
  let z := run A (headFn head) (tailFn tail) (A x+e)
  exact graphRecovery hk hp head tail A x e model hx rip (fun i => (z i).2)
    (fun i => (z i).1) rfl rfl (runStep A _ _ _) _ (stopTime (norm_nonneg _) he)

/-- An independent reference implementation by finite maximization.
It witnesses existence without assuming any forest algorithm. -/
theorem maximizing (M : Family ι) (empty : M ∅) :
    ∃ choose : Vec ι → Finset ι, ∀ p, M (choose p) ∧
      ∀ s, M s → ‖mask s p‖^2 ≤ ‖mask (choose p) p‖^2 := by
  classical
  let options := Finset.univ.filter M
  have he : options.Nonempty := ⟨∅,by simp [options,empty]⟩
  choose h hm ho using fun p : Vec ι =>
    Finset.exists_max_image options (fun s => ‖mask s p‖^2) he
  exact ⟨h,fun p => ⟨(Finset.mem_filter.mp (hm p)).2,
    fun s hs => ho p s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)⟩⟩

theorem reference (hp : 0 ≤ B) (A : Vec ι →ₗ[ℝ] F)
    (rip : UnionRIP A (WGM G g k B) (WGM G g k B) (WGM G (g+g) (k+k) (B+B))) :
    ∃ D : F → ℕ → Finset ι × Vec ι, ∀ x : Vec ι, ∀ e : F, ∀ s, WGM G g k B s →
    x ∈ coord s → ∀ n, WGM G g k B (D (A x+e) n).1 ∧
    (D (A x+e) n).2 ∈ coord (D (A x+e) n).1 ∧
    ‖x-(D (A x+e) n).2‖ ≤ (1/2:ℝ)^n*‖x‖ + 440*‖e‖ := by
  obtain ⟨c,hc⟩ := maximizing (WGM G g k B) (empty_model _ _ hp)
  obtain ⟨h,hh⟩ := maximizing (WGM G (g+g) (k+k) (B+B)) (empty_model _ _ (by positivity))
  have head : Head (WGM G g k B) (WGM G g k B) (WGM G (g+g) (k+k) (B+B)) h := by
    intro p
    refine ⟨(hh p).1,fun s a t b => ?_⟩
    linarith only [(hh p).2 _ (merge a b),sq_nonneg ‖mask (h p) p‖]
  have tail : Tail (WGM G g k B) (WGM G g k B) c := by
    intro p
    refine ⟨(hc p).1,fun s hs => ?_⟩
    have le : ‖p-mask (c p) p‖ ≤ ‖p-mask s p‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [complement,complement]
      linarith [(hc p).2 s hs]
    linarith [norm_nonneg (p-mask s p)]
  refine ⟨run A h c,fun x e s hs hx n => ?_⟩
  let z := run A h c (A x+e)
  exact theorem12 rip head tail hs hx (fun i => (z i).2) (fun i => (z i).1)
    rfl (empty_model _ _ hp) (runStep _ _ _ _) n
end
end Papers.Graph
