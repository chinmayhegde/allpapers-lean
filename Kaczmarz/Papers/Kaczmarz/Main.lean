import Papers.Kaczmarz.RowFormula
import Papers.Kaczmarz.Instability
import Papers.Kaczmarz.Gap
import Papers.Kaczmarz.Propagation
import Papers.Kaczmarz.LeastSquares
import Papers.Kaczmarz.Contraction
open Filter Metric
open scoped InnerProductSpace Topology NNReal
namespace Papers.Kaczmarz.System
noncomputable section
variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype L]
    (s : System E L) {ω : ℝ} [FiniteDimensional ℝ E]

theorem limit (ho : 0 < ω) (hu : ω < 2) :
    ∃ u ∈ s.space, s.Q ω u = u ∧
      (∀ v ∈ s.space, s.Q ω v = v → v = u) ∧
      ∀ v ∈ s.space, Tendsto (fun n => (s.Q ω)^[n] v) atTop (𝓝 u) := by
  obtain ⟨q,hq,lt,b⟩ := s.uniform ho hu
  let F : s.space → s.space := fun v => ⟨s.Q ω v,s.preserves ω v.property⟩
  have hf : ContractingWith (⟨q,hq⟩ : ℝ≥0) F := by
    refine ⟨show q < 1 from lt,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (s.Q ω x) (s.Q ω y) ≤ q*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,diff]
    exact b _ (s.space.sub_mem x.property y.property)
  let u := ContractingWith.fixedPoint F hf
  refine ⟨u,u.property,congrArg Subtype.val hf.fixedPoint_isFixedPt,?_,?_⟩
  · intro v hv eq
    exact congrArg Subtype.val (hf.fixedPoint_unique (x := ⟨v,hv⟩) (Subtype.ext eq))
  intro v hv
  have e (n : ℕ) : (F^[n] ⟨v,hv⟩).val = (s.Q ω)^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (s.Q ω) ih
  simp_rw [← e]
  exact (continuous_subtype_val.tendsto _).comp (hf.tendsto_iterate_fixedPoint ⟨v,hv⟩)

theorem theorem4 (ho : 0 < ω) (hu : ω < 2) {z : E} (hz : s.Sol z) :
    ∃ u ∈ s.space, s.Sol u ∧ (∀ v, s.Sol v → ‖u‖ ≤ ‖v‖) ∧
      ∀ v ∈ s.space, Tendsto (fun n => (s.Q ω)^[n] v) atTop (𝓝 u) := by
  let u : E := s.space.orthogonalProjection z
  have mem : u ∈ s.space := (s.space.orthogonalProjection z).property
  have sol : s.Sol u := by
    intro i r hr
    have a := s.space.orthogonalProjection_inner_eq_zero z r.1 (Submodule.subset_span ⟨i,r,hr,rfl⟩)
    rw [inner_sub_left,hz i r hr] at a
    exact (sub_eq_zero.mp a).symm
  obtain ⟨y,_,_,uniq,h⟩ := s.limit ho hu
  refine ⟨u,mem,sol,?_,by rw [uniq _ mem (s.fixed ω sol)]; exact h⟩
  intro v hv
  have null : s.Null (v-u) := by
    intro i r hr
    rw [inner_sub_left,hv i r hr,sol i r hr,sub_self]
  have a := norm_add_sq_real (v-u) u
  rw [sub_add_cancel,s.perp null mem] at a
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖v-u‖]) (norm_nonneg _)

theorem theorem2 (ho : 0 < ω) (hu : ω < 2) {u : E} (h : s.Sol u)
    (uniq : ∀ v, s.Sol v → v = u) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ (∀ v, ‖s.Q ω v-u‖ ≤ q*‖v-u‖) ∧
      ∀ v, Tendsto (fun n => (s.Q ω)^[n] v) atTop (𝓝 u) := by
  have span (v : E) : v ∈ s.space := by
    let p : E := s.space.orthogonalProjection v
    have b : s.Sol (u+(v-p)) := by
      intro i r hr
      have a := s.space.orthogonalProjection_inner_eq_zero v r.1 (Submodule.subset_span ⟨i,r,hr,rfl⟩)
      rw [inner_add_left,h i r hr,a,add_zero]
    have e : v = p := sub_eq_zero.mp (add_eq_left.mp (uniq _ b))
    exact e.symm ▸ (show p ∈ s.space from (s.space.orthogonalProjection v).property)
  obtain ⟨q,hq,lt,b⟩ := s.uniform ho hu
  refine ⟨q,hq,lt,fun v => ?_,fun v => ?_⟩
  · have a := s.diff ω v u
    rw [s.fixed ω h] at a
    rw [a]; exact b _ (span _)
  obtain ⟨y,_,sol,_,lim⟩ := s.theorem4 ho hu h
  rw [← uniq y sol]
  exact lim _ (span v)

/-- Robustness at finite time, for a perturbed evolution whose aggregate
error in a round is at most 2KM. The norm contraction q is used here. -/
theorem perturbation (ho : 0 < ω) (hu : ω < 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (u : E), u ∈ s.space → s.Q ω u = u →
      ∀ (v : ℕ → E), (∀ i, v i ∈ s.space) → ∀ K M : ℝ,
      (∀ i, ‖v (i+1)-s.Q ω (v i)‖ ≤ 2*K*M) →
      ∀ t : ℕ, ‖v t-u‖ ≤ q^t*‖v 0-u‖ + (1-q^t)*(2*K*M/(1-q)) := by
  obtain ⟨q,hq,lt,b⟩ := s.uniform ho hu
  refine ⟨q,hq,lt,?_⟩
  intro u mem fixed v hv K M err t
  apply iterate_bound (fun i => ‖v i-u‖) _ _ hq _ t
  intro i
  have a := b _ (s.space.sub_mem (hv i) mem)
  rw [← diff,fixed] at a
  rw [mul_div_cancel₀ _ (sub_pos.mpr lt).ne']
  linarith only [a,err i,triangle (v (i+1)) (s.Q ω (v i)) u]
end
end Papers.Kaczmarz.System

namespace Papers.Kaczmarz.System
noncomputable section
variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype L]
  (s : System E L) [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rescale {ω : ℝ} (ho : 0 < ω) {v : E} (fixed : s.Q ω v = v)
    {u z : E} {c : ℝ} (e : z-u = c • (v-u)) :
    s.G ω z - s.G ω u = c • (-s.G ω u) := by
  have a := s.diff ω z u
  rw [e,s.scale,← s.diff,fixed,s.update_eq ω z,s.update_eq ω u,
      sub_sub_sub_comm,e, show v-(u-ω • s.G ω u) = v-u+ω • s.G ω u by abel,smul_add] at a
  rw [sub_eq_add_neg (c • (v-u)),add_right_inj] at a
  apply (smul_right_injective E ho.ne')
  dsimp only
  rw [smul_sub,smul_comm ω c,smul_neg,smul_neg]
  exact neg_eq_iff_eq_neg.mp a

theorem small_relaxation {u : E} (hu : u ∈ s.space) (normal : s.G 0 u = 0)
    (f : ℝ → E) (hf : ∀ ω ∈ Set.Ioo (0:ℝ) 2, f ω ∈ s.space ∧ s.Q ω (f ω) = f ω) :
    Tendsto f (𝓝[>] 0) (𝓝 u) := by
  letI : ProperSpace s.space := FiniteDimensional.proper ℝ _
  rw [Metric.tendsto_nhds]
  intro ε he
  let N : Set (ℝ × s.space) := {p | ‖s.G p.1 u‖ < ‖s.G p.1 (u+ε • p.2.val)-s.G p.1 u‖}
  have op : IsOpen N := by
    have a : Continuous (fun p : ℝ × s.space => s.G p.1 u) :=
      s.continuous_G.comp (continuous_fst.prodMk continuous_const)
    have b : Continuous (fun p : ℝ × s.space => s.G p.1 (u+ε • p.2.val)) :=
      s.continuous_G.comp (continuous_fst.prodMk (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).const_smul ε)))
    exact isOpen_lt a.norm (b.sub a).norm
  have incl : ({0} : Set ℝ) ×ˢ sphere (0:s.space) 1 ⊆ N := by
    rintro ⟨a,v⟩ ⟨ha,hv⟩
    have h : a = 0 := ha
    subst a
    have unit : ‖v.val‖ = 1 := by simpa using hv
    change ‖s.G 0 u‖ < ‖s.G 0 (u+ε • v.val)-s.G 0 u‖
    rw [normal,norm_zero,sub_zero,s.zero_formula (u+_),map_add,add_right_comm,
      ← s.zero_formula,normal,zero_add]
    apply norm_pos_iff.mpr
    intro eq
    have bad := s.B_ker (s.space.smul_mem ε v.property) eq
    rw [smul_eq_zero] at bad
    simp [bad.resolve_left he.ne'] at unit
  obtain ⟨U,W,hU,_,zero,full,b⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) op incl
  have ev : ∀ᶠ ω in 𝓝[>] (0:ℝ), ω ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (Set.singleton_subset_iff.mp zero))
  filter_upwards [ev, self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (by norm_num : (0:ℝ)<2))] with ω hw ho ht
  obtain ⟨mem,fix⟩ := hf ω ⟨ho,ht⟩
  rw [dist_eq_norm]
  apply lt_of_not_ge
  intro big
  have pos := he.trans_le big
  let d := ‖f ω-u‖
  let v : s.space := ⟨d⁻¹ • (f ω-u), s.space.smul_mem _ (s.space.sub_mem mem hu)⟩
  have hv : v ∈ sphere (0:s.space) 1 := by
    rw [mem_sphere,dist_zero_right]
    change ‖d⁻¹ • (f ω-u)‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
    exact inv_mul_cancel₀ pos.ne'
  have a : ‖s.G ω u‖ < ‖s.G ω (u+ε • v.val)-s.G ω u‖ := b (show (ω,v) ∈ U ×ˢ W from ⟨hw,full hv⟩)
  have e : u+ε • v.val-u = (ε/d) • (f ω-u) := by rw [add_sub_cancel_left,div_eq_mul_inv,mul_smul]
  rw [s.rescale ho fix e,norm_smul,norm_neg,Real.norm_of_nonneg (div_nonneg he.le pos.le)] at a
  exact a.not_le (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one pos).mpr big))

theorem theorem14 :
    ∃ f : ℝ → E, ∃ u ∈ s.space, (∀ y : E, s.loss u ≤ s.loss y) ∧
      (∀ ω ∈ Set.Ioo (0:ℝ) 2, ∀ v ∈ s.space,
        Tendsto (fun t => (s.Q ω)^[t] v) atTop (𝓝 (f ω))) ∧ Tendsto f (𝓝[>] 0) (𝓝 u) := by
  obtain ⟨u,hu,h⟩ := s.normal
  have a (ω : ℝ) : ∃ y, ω ∈ Set.Ioo (0:ℝ) 2 → y ∈ s.space ∧ s.Q ω y = y ∧
      ∀ v ∈ s.space, Tendsto (fun t => (s.Q ω)^[t] v) atTop (𝓝 y) := by
    by_cases hw : ω ∈ Set.Ioo (0:ℝ) 2
    · obtain ⟨y,mem,eq,_,lim⟩ := s.limit hw.1 hw.2
      exact ⟨y,fun _ => ⟨mem,eq,lim⟩⟩
    exact ⟨0,fun he => (hw he).elim⟩
  choose f hf using a
  exact ⟨f,u,hu,s.minimum h,fun ω hw => (hf ω hw).2.2,
    s.small_relaxation hu h f (fun ω hw => ⟨(hf ω hw).1,(hf ω hw).2.1⟩)⟩
end
end Papers.Kaczmarz.System

namespace Papers.Kaczmarz
noncomputable section
variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype L]
    [FiniteDimensional ℝ E] {ω : ℝ}

theorem lemma6 (ho : 0 < ω) (hu : ω < 2) (rs : List (E × ℝ))
    (unit : ∀ r ∈ rs, ‖r.1‖ = 1) (z : ℕ → E) (b : ∀ i, ‖z i‖ ≤ 1)
    (h : Tendsto (fun i => ‖(zeroRows rs).foldr (relax ω) (z i)‖) atTop (𝓝 1)) :
    Tendsto (fun i => z i-(zeroRows rs).foldr (relax ω) (z i)) atTop (𝓝 0) := by
  letI := FiniteDimensional.proper ℝ E
  apply gap (fun x => (zeroRows rs).foldr (relax ω) x)
    ((path_continuous _).comp (continuous_const.prodMk continuous_id)) _ z b h
  intro x rev
  have a := (strict_path ho hu (zeroRows rs) x 0
    (by rintro r hr; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr; exact unit v hv)
    (by rintro r hr; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr; simp)).2
  exact (a (by simpa using rev)).1

namespace System
variable (s : System E L)

theorem lemma7 (ho : 0 < ω) (hu : ω < 2) (z : ℕ → E) (b : ∀ i, ‖z i‖ ≤ 1)
    (h : Tendsto (fun i => ‖s.P ω (z i)‖) atTop (𝓝 1)) :
    Tendsto (fun i => z i-s.P ω (z i)) atTop (𝓝 0) :=
  letI := FiniteDimensional.proper ℝ E
  gap _ (s.continuous_P ω) (fun x rev => (s.lemma8 ho hu x).mpr ((s.strict ho hu x).2 rev)) z b h

theorem lemma9 (ho : 0 < ω) (hu : ω < 2) (x : E) :
    Tendsto (fun i => (s.P ω)^[i] x) atTop (𝓝 (x-(s.space.orthogonalProjection x : E))) := by
  let u := x-(s.space.orthogonalProjection x : E)
  have fixed : s.P ω u = u := by
    apply (s.lemma8 ho hu u).mpr
    exact fun i r hr => s.space.orthogonalProjection_inner_eq_zero _ _ (Submodule.subset_span ⟨i,r,hr,rfl⟩)
  have a : x-u ∈ s.space := by unfold u; rw [sub_sub_cancel]; exact (s.space.orthogonalProjection x).property
  obtain ⟨q,hq,lt,b⟩ := s.uniform ho hu
  have l (i : ℕ) : (s.P ω)^[i] x-u ∈ s.space ∧ ‖(s.P ω)^[i] x-u‖ ≤ q^i*‖x-u‖ := by
    induction i with
    | zero => exact ⟨a,by simp⟩
    | succ i ih =>
      have diff' (v : E) : s.P ω v-u = s.P ω (v-u) := by
        have r (z : E) : s.P ω z = s.Q ω z - s.Q ω 0 := by simpa using (s.diff ω z 0).symm
        calc
          _ = s.P ω v - s.P ω u := by rw [fixed]
          _ = _ := by rw [r v,r u,sub_sub_sub_cancel_right,diff]
      rw [Function.iterate_succ_apply',diff',pow_succ',mul_assoc]
      refine ⟨?_,(b _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hq)⟩
      have m := s.space.sub_mem (s.preserves ω ih.1) (s.preserves ω s.space.zero_mem)
      rw [diff,sub_zero] at m
      exact m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).mul_const ‖x-u‖
  rw [zero_mul] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => norm_nonneg _) (fun i => (l i).2)

omit [FiniteDimensional ℝ E] in
theorem node_limit {α : Type} {l : Filter α} (rs : List (E × ℝ)) {f : α → E}
    {w : α → ℝ} {u : E} (hw : Tendsto w l (𝓝 ω)) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => rs.foldr (relax (w i)) (f i)) l (𝓝 (rs.foldr (relax ω) u)) :=
  ((path_continuous rs).tendsto (ω,u)).comp (hw.prodMk_nhds hf)

omit [FiniteDimensional ℝ E] in
theorem pool_limit {α : Type} {l : Filter α} {f : L → α → E} {u : L → E}
    (hf : ∀ j, Tendsto (f j) l (𝓝 (u j))) :
    Tendsto (fun i => ∑ j, s.w j • f j i) l (𝓝 (∑ j, s.w j • u j)) :=
  tendsto_finset_sum _ fun j _ => (hf j).const_smul _
end System
end
end Papers.Kaczmarz
