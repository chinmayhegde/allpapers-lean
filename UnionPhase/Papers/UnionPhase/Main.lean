import Papers.Phase.Iteration
import Papers.ModelCS.Solver
import Papers.Core

open scoped InnerProductSpace
namespace Papers.UnionPhase
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Distance modulo the action of {±1}. -/
def phaseDist (x y : E) := min ‖x-y‖ ‖x+y‖

theorem contraction (A : E → F) (x old next u : E) (z : F) {δ ρ : ℝ}
    (hd : δ < 1) (align : u = x ∨ u = -x)
    (feasible : ‖A next-z‖ ≤ ‖A u-z‖)
    (embed : (1-δ)*‖next-u‖ ≤ ‖A next-A u‖)
    (noise : ‖A u-z‖ ≤ ρ*phaseDist old x) :
    phaseDist next x ≤ 2*ρ/(1-δ)*phaseDist old x := by
  have hm : phaseDist next x ≤ ‖next-u‖ := by
    rcases align with rfl|rfl
    · exact min_le_left _ _
    · rw [sub_neg_eq_add]
      exact min_le_right _ _
  apply hm.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hd)]
  have ht := triangle (A next) z (A u)
  rw [norm_sub_rev z (A u)] at ht
  linarith

theorem all_steps (A : E → F) (x : E) (a u : ℕ → E) (z : ℕ → F) {δ ρ : ℝ}
    (hd : δ < 1) (hp : 0 ≤ ρ) (align : ∀ i, u i = x ∨ u i = -x)
    (feasible : ∀ i, ‖A (a (i+1))-z i‖ ≤ ‖A (u i)-z i‖)
    (embed : ∀ i, (1-δ)*‖a (i+1)-u i‖ ≤ ‖A (a (i+1))-A (u i)‖)
    (noise : ∀ i, ‖A (u i)-z i‖ ≤ ρ*phaseDist (a i) x) (n : ℕ) :
    phaseDist (a n) x ≤ (2*ρ/(1-δ))^n*phaseDist (a 0) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (contraction A x _ _ _ _ hd (align n) (feasible n) (embed n) (noise n)).trans
      (mul_le_mul_of_nonneg_left ih (div_nonneg (by positivity) (sub_nonneg.mpr hd.le)))
end Papers.UnionPhase

open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding Papers.Phase Papers.ModelCS
open scoped ENNReal
namespace Papers.UnionPhase
noncomputable section
variable {V : Type} [Fintype V] {n k : ℕ} {M : Finset (Submodule ℝ (Vec V))}
  {x : Vec V}

def signals (M : Finset (Submodule ℝ (Vec V))) : Set (Vec V) := {v | Model (M : Set _) v}

theorem flip (hx : x ∈ signals M) : -x ∈ signals M := by
  obtain ⟨S,hs,hx⟩ := hx
  exact ⟨S,hs,S.neg_mem hx⟩

theorem fit (hm : M.Nonempty) (A : Vec V →ₗ[ℝ] Vec (Fin n)) (z : Vec (Fin n)) :
    ∃ b ∈ signals M, ∀ v ∈ signals M, ‖A b-z‖ ≤ ‖A v-z‖ := by
  obtain ⟨S,hs,y,hy,opt⟩ := best (fun S => S.map A) M hm z
  obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hy
  refine ⟨b,⟨S,hs,hb⟩,?_⟩
  rintro v ⟨T,ht,hv⟩
  exact opt T ht _ (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)

def update (hm : M.Nonempty) (A : Vec V →ₗ[ℝ] Vec (Fin n)) (y : Vec (Fin n)) (v : Vec V) :=
  (fit hm A (data (A v) y)).choose

/-- Lemma 4.2, oriented toward the representative x. -/
theorem lemma42 (hn : 0 < n) (sz : ∀ U ∈ M, finrank ℝ U ≤ k) (hx : x ∈ signals M) :
    iid V n {r | ¬Stable (matrix r) x (signals M)} ≤ M.card * price n (2*k) :=
  stable_prob hn M id sz (fun _ h => h) hx

theorem step (hm : M.Nonempty) (A : Vec V →ₗ[ℝ] Vec (Fin n)) (hx : x ∈ signals M)
    (good : GoodAt A x (signals M)) (neg : Stable A (-x) (signals M))
    {v : Vec V} (hv : v ∈ signals M) (near : phaseDist v x ≤ radius*‖x‖) :
    let u := update hm A (magnitude (A x)) v
    u ∈ signals M ∧ phaseDist u x ≤ 0.1 * phaseDist v x := by
  let z := data (A v) (magnitude (A x))
  obtain ⟨feas,opt⟩ := (fit hm A z).choose_spec
  have aux (u : Vec V) (hu : u ∈ signals M) (a : u = x ∨ u = -x)
      (b : ‖A u-z‖ ≤ 0.03*phaseDist v x) :
      phaseDist (fit hm A z).choose x ≤ 0.1 * phaseDist v x := by
    have h := contraction A x v _ u z (δ := 0.01) (by norm_num) a (opt u hu)
      (by convert lower good.1 feas hu using 2; norm_num) b
    have p : 0 ≤ phaseDist v x := le_min (norm_nonneg _) (norm_nonneg _)
    linarith
  refine ⟨feas,?_⟩
  rcases le_total ‖v-x‖ ‖v+x‖ with l|l
  · have e : phaseDist v x = ‖v-x‖ := min_eq_left l
    apply aux x hx (.inl rfl)
    unfold z
    rw [data_mag,norm_sub_rev,e]
    exact good.2 v hv (e ▸ near)
  have e : phaseDist v x = ‖v- -x‖ := by rw [sub_neg_eq_add]; exact min_eq_right l
  apply aux (-x) (flip hx) (.inr rfl)
  have b := neg v hv (by rw [norm_neg,← e]; exact near)
  rw [map_neg,sign_free] at b
  unfold z
  rw [data_mag,norm_sub_rev,map_neg,e]
  exact b

def Descent (hm : M.Nonempty) (A : Vec V →ₗ[ℝ] Vec (Fin n)) (x : Vec V) :=
  ∀ v ∈ signals M, phaseDist v x ≤ radius*‖x‖ → ∀ t : ℕ,
    let F := update hm A (magnitude (A x))
    let u := F^[t] v
    u ∈ signals M ∧ phaseDist u x ≤ 0.1^t * phaseDist v x ∧
      phaseDist (F u) x ≤ 0.1 * phaseDist u x

/-- Theorem 4.1 with explicit constants. One Gaussian draw is used for
all iterations and all starts within the stated distance modulo sign. -/
theorem theorem41 (hn : 0 < n) (hm : M.Nonempty) (sz : ∀ U ∈ M, finrank ℝ U ≤ k)
    (hx : x ∈ signals M) :
    iid V n {r | ¬Descent hm (matrix r) x} ≤ cost n k M.card + M.card * price n (2*k) := by
  have h := good_prob hn M id sz (X := signals M) (fun _ e => e) hx
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add h (lemma42 hn sz (flip hx))))
  apply measure_mono
  intro r bad
  by_contra no
  have ok {v : Vec V} (hv : v ∈ signals M) := step (v := v) hm (matrix r) hx (not_not.mp (fun a => no (.inl a)))
    (not_not.mp (fun a => no (.inr a))) hv
  apply bad
  intro v hv near t
  induction t with
  | zero => exact ⟨hv,by simp,(ok hv near).2⟩
  | succ t ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have hh := ih.2.1.trans ((mul_le_of_le_one_left (le_min (norm_nonneg _) (norm_nonneg _))
      (pow_le_one₀ (by norm_num) (by norm_num))).trans near)
    have mem := (ok ih.1 hh).1
    have near' := ih.2.2.trans ((mul_le_of_le_one_left (le_min (norm_nonneg _) (norm_nonneg _))
      (by norm_num)).trans hh)
    exact ⟨mem,ih.2.2.trans (mul_le_mul_of_nonneg_left ih.2.1 (by norm_num)),(ok mem near').2⟩
end
end Papers.UnionPhase
