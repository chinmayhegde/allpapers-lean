import Papers.Graph.Forest
import Papers.Graph.Audit

/-! The repeated-column counterexample in the actual weighted graph model,
with connected supports of the desired size and unit edge weights. -/
noncomputable section
namespace Papers.Graph.Audit
variable {n k : ℕ}
abbrev Vertex (n : ℕ) := Fin (n+2)

def unitPath (n : ℕ) : Network (Vertex n) :=
  fun u v w => (u.val+1 = v.val ∨ v.val+1 = u.val) ∧ w = 1

theorem empty_of_zero {r k : ℕ} {w : ℝ} {S : Finset (Vertex n)}
    (f : Spans (unitPath n) S r k w) (h : r = 0) : S = ∅ := by
  induction f with
  | empty => rfl
  | root => omega
  | link _ mem _ _ _ ih =>
    rw [ih h] at mem
    exact (Finset.not_mem_empty _ mem).elim

/-- A path forest with at most one root has diameter at most its edge count. -/
theorem diameter {r k : ℕ} {w : ℝ} {S : Finset (Vertex n)}
    (f : Spans (unitPath n) S r k w) (hr : r ≤ 1) :
    ∀ i ∈ S, ∀ j ∈ S, i.val ≤ j.val + k := by
  induction f with
  | empty => simp
  | root a _ _ =>
    rw [empty_of_zero a (by omega)]
    simp
  | @link s r k w u v c a hu _ edge _ ih =>
    have ha := ih hr
    intro i hi j hj
    have he := edge.1
    rcases Finset.mem_insert.mp hi with rfl | hi1 <;>
      rcases Finset.mem_insert.mp hj with rfl | hj1
    · omega
    · have := ha _ hu _ hj1; omega
    · have := ha _ hi1 _ hu; omega
    · have := ha _ hi1 _ hj1; omega

def foldEnds (n : ℕ) : Vec (Vertex n) →ₗ[ℝ] Vec (Fin (n+1)) where
  toFun x := (WithLp.equiv 2 (Fin (n+1) → ℝ)).symm
    (X ((fun i => x i.castSucc),x (Fin.last (n+1))))
  map_add' := by
    intro x y; ext i
    change (if i = 0 then (x+y) i.castSucc + (x+y) (Fin.last (n+1)) else (x+y) i.castSucc) =
      X ((fun j => x j.castSucc),x (Fin.last (n+1))) i +
      X ((fun j => y j.castSucc),y (Fin.last (n+1))) i
    by_cases hi : i = 0 <;> simp [X,hi]; ring
  map_smul' := by
    intro t x; ext i
    change (if i = 0 then (t • x) i.castSucc + (t • x) (Fin.last (n+1)) else (t • x) i.castSucc) =
      t * X ((fun j => x j.castSucc),x (Fin.last (n+1))) i
    by_cases hi : i = 0 <;> simp [X,hi,mul_add]

theorem graph_rip {B : ℝ} {S : Finset (Vertex n)} (short : k ≤ n)
    (hs : WGM (unitPath n) 1 k B S) : RIP (foldEnds n) (coord S) 0 := by
  obtain ⟨r,m,w,hf,hr,hm,_⟩ := hs
  intro x hx
  have disj : x 0 = 0 ∨ x (Fin.last (n+1)) = 0 := by
    by_cases h : (0:Vertex n) ∈ S
    · right
      apply hx
      intro he
      have hot := diameter hf hr _ he _ h
      rw [Fin.val_last, Fin.val_zero] at hot
      omega
    exact Or.inl (hx _ h)
  have eq (i : Fin (n+1)) : ((foldEnds n) x i)^2 =
      (x i.castSucc)^2 + if i = 0 then (x (Fin.last (n+1)))^2 else 0 := by
    change (X ((fun j => x j.castSucc),x (Fin.last (n+1))) i)^2 = _
    by_cases hi : i = 0
    · subst i; rcases disj with h|h <;> simp [X,h]
    simp [X,hi]
  have hn : ‖foldEnds n x‖^2 = ‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc
      (fun i : Vertex n => ‖x i‖^2)]
    simp [Real.norm_eq_abs,eq,Finset.sum_add_distrib]
  simp [hn]

theorem build_chain (v : ℕ → Vertex n)
    (hi : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j)
    (he : ∀ i < k, unitPath n (v i) (v (i+1)) 1) :
    ∃ S, Spans (unitPath n) S 1 k k ∧ v 0 ∈ S ∧ v k ∈ S ∧ ∀ x ∈ S, ∃ i ≤ k, v i = x := by
  induction k with
  | zero =>
    exact ⟨{v 0},by simpa using (Spans.root (G:=unitPath n) Spans.empty
      (Finset.not_mem_empty (v 0))),by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,h,h0,hk,hs⟩ := ih (fun i h j h' => hi i (by omega) j (by omega))
      (fun i h => he i (by omega))
    have fresh : v (k+1) ∉ S := by
      intro hmem
      obtain ⟨i,hil,e⟩ := hs _ hmem
      have := hi i (by omega) _ le_rfl e
      omega
    refine ⟨insert (v (k+1)) S,?_,Finset.mem_insert_of_mem h0,Finset.mem_insert_self _ _,?_⟩
    · rw [Nat.cast_succ]; exact h.link hk fresh (he k (by omega)) zero_le_one
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hs'
    · exact ⟨_,le_rfl,rfl⟩
    obtain ⟨i,hil,e⟩ := hs _ hs'
    exact ⟨i,by omega,e⟩

def allowed (n k : ℕ) (x : Vec (Vertex n)) : Prop :=
  ∃ S, Spans (unitPath n) S 1 k k ∧ x ∈ coord S

theorem endpoints (hk : k ≤ n+1) :
    allowed n k (EuclideanSpace.single 0 1) ∧
    allowed n k (EuclideanSpace.single (Fin.last (n+1)) 1) := by
  have aux (v : ℕ → Vertex n)
      (hi : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j)
      (he : ∀ i < k, unitPath n (v i) (v (i+1)) 1) :
      allowed n k (EuclideanSpace.single (v 0) 1) := by
    obtain ⟨S,a,h,_,_⟩ := build_chain v hi he
    exact ⟨S,a,fun i hn => by
      rw [EuclideanSpace.single_apply,if_neg (show i ≠ v 0 from fun e => hn (e.symm ▸ h))]⟩
  constructor
  · exact aux (fun i => ⟨min i (n+1),by omega⟩)
      (by intro i h j h' e; simp [min_eq_left (h.trans hk),min_eq_left (h'.trans hk)] at e; exact e)
      (by intro i h; exact ⟨Or.inl (by simp; omega),rfl⟩)
  · exact aux (fun i => ⟨n+1-i,by omega⟩)
      (by intro i h j h' e; simp at e; omega)
      (by intro i h; exact ⟨Or.inr (by simp; omega),rfl⟩)

theorem same_data (n : ℕ) :
    (EuclideanSpace.single 0 1 : Vec (Vertex n)) ≠
      EuclideanSpace.single (Fin.last (n+1)) 1 ∧
    foldEnds n (EuclideanSpace.single 0 1) =
      foldEnds n (EuclideanSpace.single (Fin.last (n+1)) 1) := by
  have hn : Fin.last (n+1) ≠ (0:Vertex n) := by
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  have eq : foldEnds n (EuclideanSpace.single 0 1) =
      foldEnds n (EuclideanSpace.single (Fin.last (n+1)) 1) := by
    ext i
    have hz : i.castSucc = 0 ↔ i = 0 := by
      rw [← Fin.castSucc_zero]; exact (Fin.castSucc_injective _).eq_iff
    by_cases hi : i = 0 <;>
      simp [foldEnds,X,EuclideanSpace.single_apply,hz,hi,hn,Fin.castSucc_ne_last]
  refine ⟨fun hv => ?_,eq⟩
  have hh := congrArg (fun v : Vec (Vertex n) => v 0) hv
  simp [EuclideanSpace.single_apply,Ne.symm hn] at hh

/-- Exact isometry on every enlarged one-root forest still does not imply
injectivity on the original model. Both witnesses have exact-size certificates. -/
theorem graph_collision (hk : k ≤ n+1) :
    (∀ j ≤ n, ∀ B, ∀ S, WGM (unitPath n) 1 j B S → RIP (foldEnds n) (coord S) 0) ∧
    ¬∃ D : Vec (Fin (n+1)) → Vec (Vertex n), ∀ x, allowed n k x → D (foldEnds n x) = x := by
  refine ⟨fun _ h _ _ => graph_rip h,?_⟩
  rintro ⟨D, inv⟩
  obtain ⟨hl,hr⟩ := endpoints hk
  obtain ⟨hne,eq⟩ := same_data n
  exact hne ((inv _ hl).symm.trans ((congrArg D eq).trans (inv _ hr)))

/-- Even a decoder told the exact positive noise norm cannot satisfy the uniform
stability conclusion. Both signals have norm one and receive identical noise. -/
theorem no_stability (hk : k ≤ n+1) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (D : ℝ → Vec (Fin (n+1)) → Vec (Vertex n)) :
    ∃ e : Vec (Fin (n+1)), 0 < ‖e‖ ∧ ‖e‖ < ε ∧
      ∃ x, allowed n k x ∧ C*‖e‖ < ‖x-D ‖e‖ (foldEnds n x+e)‖ := by
  let a := (EuclideanSpace.single 0 1 : Vec (Vertex n))
  let b := (EuclideanSpace.single (Fin.last (n+1)) 1 : Vec (Vertex n))
  obtain ⟨hna,hab⟩ := same_data n
  have hd : 0 < ‖a-b‖ := norm_sub_pos_iff.mpr hna
  let t := min (ε/2) (‖a-b‖/(2*C+1))
  have ht : 0 < t := lt_min (half_pos he) (div_pos hd (by linarith))
  let e : Vec (Fin (n+1)) := EuclideanSpace.single 0 t
  have hn : ‖e‖ = t := by simp [e,Real.norm_eq_abs,abs_of_pos ht]
  refine ⟨e,by rw [hn]; exact ht,by rw [hn]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self he),?_⟩
  obtain ⟨h1,h2⟩ := endpoints hk
  by_contra! hu
  have hl := hu a h1
  have hr := hu b h2
  have heq : foldEnds n a = foldEnds n b := hab
  rw [heq] at hl
  have tri := norm_sub_le_norm_sub_add_norm_sub a (D ‖e‖ (foldEnds n b+e)) b
  rw [norm_sub_rev (D ‖e‖ (foldEnds n b+e)) b] at tri
  have hit := (le_div_iff₀ (show 0 < 2*C+1 by linarith)).mp
    (show t ≤ ‖a-b‖/(2*C+1) from min_le_right _ _)
  rw [hn] at hl hr tri
  linarith only [ht,hit,tri,hl,hr]

theorem unit_weight {S : Finset (Vertex n)} {r : ℕ} {w : ℝ}
    (hs : Spans (unitPath n) S r k w) : w = k := by
  induction hs with
  | empty => simp
  | root _ _ ih => exact ih
  | link _ _ _ edge _ ih => rw [ih,edge.2,Nat.cast_succ]

/-- With the exact-size convention from Definition 1, the comparison
family for s=2, g=B=1 is nonempty, but the proposed size-five output
family has no member of weight at most two on the five-vertex unit path. -/
theorem exact_size_issue :
    (∃ S, Spans (unitPath 3) S 1 1 1 ∧ S.card = 2) ∧
    ¬ ∃ S r j w, Spans (unitPath 3) S r j w ∧ r ≤ 1 ∧ S.card = 5 ∧ w ≤ 2 := by
  constructor
  · obtain ⟨S,hs,_⟩ := (endpoints (n:=3) (k:=1) (by decide)).1
    exact ⟨S,by simpa using hs,(forest_size hs).1⟩
  · rintro ⟨S,r,j,w,hs,hr,hc,hw⟩
    rw [unit_weight hs] at hw
    have hj : j ≤ 2 := by exact_mod_cast hw
    have hh := (forest_size hs).1
    omega

end Papers.Graph.Audit
