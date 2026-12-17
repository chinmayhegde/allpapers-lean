import Papers.Incoherent.Dynamics
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped InnerProductSpace
open Finset Filter
noncomputable section
namespace Papers.Incoherent
variable {I J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : I → E} {V : J → E} {k l : ℕ} {μ : ℝ}

def sparse (U : I → E) (k : ℕ) : Set E :=
  {x | ∃ s : Finset I, s.card ≤ k ∧ ∃ a : I → ℝ, x = ∑ i ∈ s, a i • U i}

theorem sparse_zero (U : I → E) (k : ℕ) : (0:E) ∈ sparse U k :=
  ⟨∅,by simp,fun _ => 0, by simp⟩

theorem sparse_sub {x y : E} (hx : x ∈ sparse U k) (hy : y ∈ sparse U k) :
    x-y ∈ sparse U (2*k) := by
  classical
  obtain ⟨s,hs,a,rfl⟩ := hx
  obtain ⟨t,ht,b,rfl⟩ := hy
  refine ⟨s ∪ t,(card_union_le _ _).trans (by omega),
    fun i => (if i ∈ s then a i else 0) - (if i ∈ t then b i else 0),?_⟩
  have extend (r w : Finset I) (h : r ⊆ w) (c : I → ℝ) :
      ∑ i ∈ w, (if i ∈ r then c i else 0) • U i = ∑ i ∈ r, c i • U i := by
    rw [← sum_subset h (f := fun i => (if i ∈ r then c i else 0) • U i)
      (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]
  simp only [sub_smul,sum_sub_distrib,extend s _ subset_union_left a,
    extend t _ subset_union_right b]

theorem energy (h : Orthonormal ℝ U) (s : Finset I) (a : I → ℝ) :
    ∑ i ∈ s, a i^2 = ‖∑ i ∈ s, a i • U i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,h.inner_sum]
  simp [sq]

/-- Lemma 4. No support or energy facts about the differences are inputs. -/
theorem sparse_apart (hU : Orthonormal ℝ U) (hV : Orthonormal ℝ V)
    (hm : 0 ≤ μ) (coh : ∀ i j, |⟪U i,V j⟫_ℝ| ≤ μ) (k l : ℕ) :
    Apart (sparse U k) (sparse V l) (μ*(k+l)) := by
  intro x hx a ha y hy b hb
  obtain ⟨s,hs,u,hu⟩ := sparse_sub hx ha
  obtain ⟨t,ht,v,hv⟩ := sparse_sub hy hb
  rw [hu,hv]
  exact lemma4 s t u v U V hm (fun i _ j _ => coh i j) hs ht
    (energy hU s u) (energy hV t v)

def onSupport (U : I → E) (s : Finset I) (x : E) := ∑ i ∈ s, ⟪U i,x⟫_ℝ • U i

theorem support_best (hU : Orthonormal ℝ U) (s : Finset I) (x : E) (a : I → ℝ) :
    ‖onSupport U s x - x‖^2 ≤ ‖(∑ i ∈ s, a i • U i) - x‖^2 := by
  have h (c : I → ℝ) : ⟪∑ i ∈ s, c i • U i,x⟫_ℝ = ∑ i ∈ s, c i * ⟪U i,x⟫_ℝ := by
    simp only [sum_inner,real_inner_smul_left]
  unfold onSupport
  rw [norm_sub_sq_real,norm_sub_sq_real,← energy hU,← energy hU,h,h]
  have e := sum_nonneg (s := s) (fun i _ => sq_nonneg (a i - ⟪U i,x⟫_ℝ))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at e
  simp only [← sq]
  linarith

/-- A nearest sparse signal exists. Search finitely many supports and
use the orthogonal projection on each, permitting arbitrary ties. -/
theorem sparse_project [Fintype I] (hU : Orthonormal ℝ U) (k : ℕ) :
    ∃ P, Project (sparse U k) 0 P := by
  classical
  let D := (univ : Finset (Finset I)).filter (fun s => s.card ≤ k)
  have hD : D.Nonempty := ⟨∅,by simp [D]⟩
  choose s hs hmin using fun x : E =>
    D.exists_min_image (fun t => ‖onSupport U t x - x‖^2) hD
  refine ⟨fun x => onSupport U (s x) x,fun x =>
    ⟨s x,(mem_filter.mp (hs x)).2,fun i => ⟪U i,x⟫_ℝ,rfl⟩,?_⟩
  rintro x _ ⟨t,ht,a,rfl⟩
  rw [add_zero]
  exact (hmin x t (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans (support_best hU t x a)

omit [InnerProductSpace ℝ E] in
theorem exchange_project {S : Set E} {P : E → E} (hp : Project S 0 P)
    {u : E} (hu : u ∈ S) (v a b : E) :
    ‖P (a + (u+v - (a+b)))-u + (b-v)‖ ≤ ‖b-v‖ := by
  have h := hp.best (a + (u+v - (a+b))) u hu
  rw [add_zero,show u-(a + (u+v - (a+b))) = b-v by abel] at h
  rw [show P (a + (u+v - (a+b)))-u + (b-v) =
    P (a + (u+v - (a+b)))-(a + (u+v - (a+b))) by abel]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Identity measurements, step one and zero initialization. -/
theorem identity_run {S T : Set E} {P Q : E → E} {ε : ℝ}
    (hp : Project S 0 P) (hq : Project T 0 Q) (hs : (0:E) ∈ S) (ht : (0:E) ∈ T)
    (hi : Apart S T ε) (he : 0 ≤ ε) (small : 11*ε < 1)
    {u v : E} (hu : u ∈ S) (hv : v ∈ T) :
    let y := run LinearMap.id id P Q (u+v)
    ∀ n, ‖(y n).1-u‖ + ‖(y n).2-v‖ ≤ (2*ε)^n * (‖u‖+‖v‖) := by
  let y := run (LinearMap.id : E →ₗ[ℝ] E) id P Q (u+v)
  have hy := valid hp hq hs ht (LinearMap.id : E →ₗ[ℝ] E) id (u+v)
  have h := pairs (fun n => (y n).1-u) (fun n => (y n).2-v) he small
    (fun i => hi _ (hy _).1 _ hu _ (hy _).2 _ hv)
    (fun i => by
      unfold Inc
      rw [real_inner_comm,mul_right_comm]
      exact hi _ (hy _).1 _ hu _ (hy _).2 _ hv)
    (fun i => exchange_project hp hu v (y i).1 (y i).2)
    (fun i => by
      have h := exchange_project hq hv u (y i).2 (y i).1
      rw [add_comm v u,add_comm (y i).2 (y i).1] at h
      exact h)
  simpa only [show y 0 = (0,0) from rfl,zero_sub,norm_neg] using h.2

/-- Corollary 1. For any tie-breaking exact projections (constructed by
sparse_project), both signals converge to their respective targets. -/
theorem corollary1 (hU : Orthonormal ℝ U) (hV : Orthonormal ℝ V)
    (hm : 0 < μ) (coh : ∀ i j, |⟪U i,V j⟫_ℝ| ≤ μ)
    (size : (k:ℝ)+l < 1/(11*μ))
    {P Q : E → E} (hp : Project (sparse U k) 0 P) (hq : Project (sparse V l) 0 Q)
    {u v : E} (hu : u ∈ sparse U k) (hv : v ∈ sparse V l) :
    let y := run LinearMap.id id P Q (u+v)
    Tendsto (fun n => ‖(y n).1-u‖ + ‖(y n).2-v‖) atTop (nhds 0) := by
  have h : 11*(μ*(k+l)) < 1 := by linarith only [(lt_div_iff₀ (by positivity : 0 < 11*μ)).mp size]
  have b := identity_run hp hq (sparse_zero _ _) (sparse_zero _ _)
    (sparse_apart hU hV hm.le coh k l) (by positivity) h hu hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 2*(μ*(k+l))) (by linarith)).mul_const (‖u‖+‖v‖)
  rw [zero_mul] at t
  exact squeeze_zero (fun n => add_nonneg (norm_nonneg _) (norm_nonneg _)) b t

end Papers.Incoherent
