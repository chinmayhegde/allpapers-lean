import Papers.Kaczmarz.Propagation
import Papers.Kaczmarz.Powers

/-! The actual tree pass realizes the pooled products. For consistent systems
each affine projection is a translate of a homogeneous step by a solution u. -/
open scoped InnerProductSpace Topology
open Filter
noncomputable section
namespace Papers.Kaczmarz.Tree
open Hilbert
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {ω : ℝ}

def family (T : Tree ι) (K : ι → Submodule 𝕜 E) (h : ∀ l, 0 < T.weight l) :
    Family 𝕜 E T.Leaves :=
  ⟨fun l => ((T.path l).map K).reverse, T.weight,h,T.weight_sum⟩

def move (K : ι → Submodule 𝕜 E) (ω : ℝ) (u : E) (i : ι) (x : E) :=
  step ω (K i) x + (u - step ω (K i) u)

theorem sweep_append (ω : ℝ) (t : List (Submodule 𝕜 E)) (L : Submodule 𝕜 E) (v : E) :
    sweep ω (t ++ [L]) v = sweep ω t (step ω L v) := by
  induction t with
  | nil => rfl
  | cons K t ih => rw [List.cons_append,sweep,sweep,LinearMap.comp_apply,LinearMap.comp_apply,ih]

def Sol (T : Tree ι) (K : ι → Submodule 𝕜 E) (u x : E) :=
  ∀ l, ∀ i ∈ T.path l, (K i).orthogonalProjection x = (K i).orthogonalProjection u

variable (T : Tree ι) (K : ι → Submodule 𝕜 E) (hw : ∀ l, 0 < T.weight l)

include hw in
theorem sol_iff (u x : E) : T.Sol K u x ↔ (T.family K hw).Null (x-u) := by
  unfold Sol Family.Null family
  simp only [List.mem_reverse,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,map_sub,sub_eq_zero]

include hw in
theorem unique_bound (hp : 0 < ω) (hu : ω < 2) {u : E} (uniq : ∀ x, T.Sol K u x → x = u) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖(T.family K hw).P ω x‖ ≤ q*‖x‖ := by
  have h : ∀ x ∈ (⊤ : Submodule 𝕜 E), ‖x‖ ≤ ‖(T.family K hw).P ω x‖ → x = 0 := by
    intro x _ he
    have hn := ((T.family K hw).bound hp hu x).2 he
    have hs : T.Sol K u (x+u) := (T.sol_iff K hw u _).mpr (by simpa using hn)
    exact add_right_cancel ((uniq _ hs).trans (zero_add u).symm)
  obtain ⟨q,hq,hl,hb⟩ := uniform_bound _ _ h
  exact ⟨q,hq,hl,fun x => hb x Submodule.mem_top⟩

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem along_eq (ω : ℝ) (u x : E) (p : List ι) :
    along (move K ω u) 0 p x - u = sweep ω (p.map K).reverse (x-u) := by
  induction p generalizing x with
  | nil => rfl
  | cons v p ih =>
    rw [along, Pi.zero_apply,add_zero,ih,List.map_cons,List.reverse_cons,sweep_append]
    congr 1
    rw [move,map_sub]; abel

include hw in
theorem run_eq (ω : ℝ) (u x : E) :
    run (move K ω u) 0 T x - u = (T.family K hw).P ω (x-u) := by
  have hs : ∑ l, T.weight l • u = u := by rw [← Finset.sum_smul,weight_sum,one_smul]
  rw [unroll,Family.P,LinearMap.sum_apply]
  conv_lhs => rhs; rw [← hs]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← smul_sub,along_eq,LinearMap.smul_apply,RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rfl

include hw in
theorem theorem2 (hp : 0 < ω) (hu : ω < 2) {u : E} (uniq : ∀ x, T.Sol K u x → x = u) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖run (move K ω u) 0 T x-u‖ ≤ q*‖x-u‖ := by
  obtain ⟨q,hq,hl,hb⟩ := T.unique_bound K hw hp hu uniq
  exact ⟨q,hq,hl,fun x => by rw [T.run_eq K hw]; exact hb _⟩

include hw in
theorem corrected18 (hp : 0 < ω) (hu : ω < 2) {u : E} (uniq : ∀ x, T.Sol K u x → x = u)
    (d : ℕ) (depth : ∀ l, (T.path l).length ≤ d) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (M : ℝ), 0 ≤ M →
    ∀ (ε δ : ℕ → ι → E), (∀ n i, ‖ε n i‖ ≤ M) → (∀ n i, ‖δ n i‖ ≤ M) →
    ∀ (x : ℕ → E), (∀ n, x (n+1) =
       run (fun i y => move K ω u i y + ε n i) (δ n) T (x n)) →
    (∀ n, ‖x n-u‖ ≤ q^n*‖x 0-u‖ + (1-q^n)*(2*d*M/(1-q))) ∧
      limsup (fun n => ‖x n-u‖) atTop ≤ 2*d*M/(1-q) := by
  obtain ⟨q,hq,hl,hb⟩ := T.theorem2 K hw hp hu uniq
  refine ⟨q,hq,hl,?_⟩
  intro M hm ε δ he hd x hx
  let b := 2*d*M/(1-q)
  have h (n : ℕ) : ‖x n-u‖ ≤ q^n*‖x 0-u‖ + (1-q^n)*b := by
    apply iterate_bound (fun i => ‖x i-u‖) q b hq _ n
    intro i
    have ht : ‖x (i+1)-run (move K ω u) 0 T (x i)‖ ≤ 2*d*M := by
      rw [hx]
      exact (lemma17 T (move K ω u) (fun j => (step ω (K j)).restrictScalars ℝ)
        (by intro j y e; rw [move, move, map_add]; exact add_right_comm _ _ _)
        (fun j v => row_lip hp hu (K j) v) (ε i) (δ i) hm (he i) (hd i) d depth (x i)).2
    rw [show (1-q)*b = 2*d*M from mul_div_cancel₀ _ (sub_pos.mpr hl).ne',add_comm (q * ‖x i-u‖)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht (hb _))
  refine ⟨h,?_⟩
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hq hl
  have ht : Tendsto (fun n : ℕ => q^n*‖x 0-u‖ + (1-q^n)*b) atTop (𝓝 b) := by
    simpa using (hz.mul_const ‖x 0-u‖).add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hz).mul_const b)
  exact (limsup_le_limsup (Eventually.of_forall h)
    (isCoboundedUnder_le_of_le atTop (fun n => norm_nonneg (x n-u))) ht.isBoundedUnder_le).trans
    ht.limsup_eq.le
end Papers.Kaczmarz.Tree
