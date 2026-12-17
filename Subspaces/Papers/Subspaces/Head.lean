import Papers.Subspaces.PriceSearch

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

def better (x : Img) (p q : Plan n) := if value x p ≤ value x q then q else p

theorem winner (x : Img) (p q : Plan n) {B : ℝ}
    (hp : (p.cost:ℝ) ≤ B) (hq : (q.cost:ℝ) ≤ B) :
    ((better x p q).cost:ℝ) ≤ B ∧ value x p ≤ value x (better x p q) ∧
    value x q ≤ value x (better x p q) := by
  unfold better
  split
  next h => exact ⟨hq,h,le_rfl⟩
  next h => exact ⟨hp,le_rfl,le_of_not_ge h⟩

theorem trim_exists (x : Img) (p : Plan n) {s : ℕ} (hs : 0 < s) :
    ∃ w : Plan n, w.cost ≤ 2*s+4 ∧ (s:ℝ)/(p.cost+s)*value x p ≤ value x w := by
  obtain ⟨j,W,h,b,e⟩ := extract_ratio x hs p.valid
  exact ⟨⟨j,W,h⟩,b,e⟩

def GoodHead (x : Img) (k : ℕ) (α τ : ℝ) (p : Plan n) :=
  (p.cost:ℝ) ≤ 4*(α*k)/τ + 4 ∧
  ∀ w : Plan n, w.cost ≤ k → (1-τ)*value x w ≤ value x p

variable {x : Graph.Vec (Fin n × Fin n)} {O : ℝ → Plan n} {α τ : ℝ} {k : ℕ}

theorem final_pair (ho : PriceOracle x α O) (ha : 1 ≤ α) (hk : 0 < k)
    (ht : 0 < τ) (hu : τ < 1) {l u : ℝ}
    (hl : 0 ≤ l) (le : l ≤ u) (big : 2*(α*k)/τ < (cheap α O l).cost)
    (small : ((cheap α O u).cost:ℝ) ≤ 2*(α*k)/τ)
    (width : (u-l)*2^(rounds n τ) = ‖x‖^2/(α*k))
    (p : Plan n) (pc : p.cost ≤ 5) (proxy : ‖x‖^2 ≤ (n:ℝ)*n*value x p)
    (hn : 0 < n) (z : Plan n)
    (c : z.cost ≤ 2*quota (α*k) τ + 4)
    (hz : let s : ℝ := quota (α*k) τ
          s/((cheap α O l).cost+s)*value x (cheap α O l) ≤ value x z) :
    GoodHead x k α τ (better x p (better x z (cheap α O u))) := by
  let A : ℝ := α*k
  let L := cheap α O l
  let R := cheap α O u
  have a : 1 ≤ A := one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hk)
  have ap : 0 < A := by linarith
  have B : 2 ≤ 2*A/τ := by rw [le_div_iff₀ ht]; linarith
  let bound := 4*A/τ+4
  have e : bound = 2*(2*A/τ)+4 := by unfold bound; ring
  obtain ⟨hs,hs',_⟩ := rounded a ht hu
  change z.cost ≤ 2*quota A τ + 4 at c
  have cz : (z.cost:ℝ) ≤ bound := by
    have r : (z.cost:ℝ) ≤ 2*(quota A τ:ℝ)+4 := by exact_mod_cast c
    rw [e]
    exact r.trans (by gcongr)
  have cr : (R.cost:ℝ) ≤ bound := by
    change (R.cost:ℝ) ≤ 2*A/τ at small
    rw [e]
    linarith only [B,small]
  have cp : (p.cost:ℝ) ≤ bound := by
    have : (p.cost:ℝ) ≤ 5 := by exact_mod_cast pc
    rw [e]
    linarith only [B,this]
  obtain ⟨cg,lz,rz⟩ := winner x z R cz cr
  obtain ⟨co,pz,gz⟩ := winner x p (better x z R) cp cg
  refine ⟨co,fun w hw => ?_⟩
  have nn : 0 ≤ value x w := sq_nonneg _
  by_cases high : τ*value x w/2 ≤ l*A
  · exact (dense_side a ht hu nn big high (quote_bound ho ha w hw hl)).trans
      (hz.trans (lz.trans gz))
  by_cases low : value x w ≤ value x p
  · exact (mul_le_of_le_one_left nn (by linarith : 1-τ ≤ 1)).trans (low.trans pz)
  have ww : (u-l)*A ≤ τ*value x w/2 := by
    have r := mul_le_mul_of_nonneg_left (resolution hn ht) (mul_nonneg (sub_nonneg.mpr le) ap.le)
    have wh : (u-l)*2^(rounds n τ)*A = ‖x‖^2 := by rw [width]; exact div_mul_cancel₀ _ ap.ne'
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*n by positivity)
    have q := mul_le_mul_of_nonneg_left (le_of_not_ge low) (show 0 ≤ (n:ℝ)*n by positivity)
    linarith only [r,mul_le_mul_of_nonneg_right (proxy.trans q) ht.le,congrArg (· * τ) wh]
  exact (sparse_side hl le (Nat.cast_nonneg _) (le_of_not_ge high) ww
    (quote_bound ho ha w hw (hl.trans le))).trans (rz.trans gz)

open Classical in
def runHead (x : Img) (hn : 0 < n) (O : ℝ → Plan n) (α τ : ℝ) (k : ℕ) :=
  let Q := cheap α O
  let cap := 2*(α*k)/τ
  if x = 0 then plain hn
  else if cap < (Q 0).cost then
    let b := narrow Q cap (rounds n τ) 0 (‖x‖^2/(α*k))
    let s := quota (α*k) τ
    let z := if h : 0 < s then (trim_exists x (Q b.1) h).choose else Q b.1
    better x (proxy x hn).choose (better x z (Q b.2))
  else Q 0

/-- Repaired Algorithm 4. Price zero dispenses with a lower bound
on the optimal k-piece energy. The full grid handles the zero input. -/
theorem head_search (ho : PriceOracle x α O) (hn : 0 < n) (ha : 1 ≤ α)
    (hk : 0 < k) (ht : 0 < τ) (hu : τ < 1) : GoodHead x k α τ (runHead x hn O α τ k) := by
  have a : 1 ≤ α*k := one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hk)
  have B : 2 ≤ 2*(α*k)/τ := by rw [le_div_iff₀ ht]; linarith
  have eq : 4*(α*k)/τ = 2*(2*(α*k)/τ) := by ring
  simp only [runHead]
  by_cases hx : x = 0
  · subst x
    rw [if_pos rfl]
    refine ⟨?_,fun w _ => ?_⟩
    · simp only [plain,Nat.cast_one]
      linarith
    · simp [value,mass,P]
  rw [if_neg hx]
  let Q := cheap α O
  by_cases big : 2*(α*k)/τ < (Q 0).cost
  · rw [if_pos big,dif_pos (rounded a ht hu).1]
    have pp := (proxy x hn).choose_spec
    obtain ⟨hl,le,b,s,w⟩ := narrow_spec Q (rounds n τ) le_rfl
      (by have : 0 < α := by linarith
          positivity) big (right_ok ho hn hx ha ht hu hk)
    rw [sub_zero] at w
    have z := (trim_exists x (Q (narrow Q (2*(α*k)/τ) (rounds n τ) 0
      (‖x‖^2/(α*k))).1) (rounded a ht hu).1).choose_spec
    exact final_pair ho ha hk ht hu hl le b s w _ pp.1 pp.2 hn _ z.1 z.2
  rw [if_neg big]
  refine ⟨by change ((Q 0).cost:ℝ) ≤ _; linarith,fun w hw => ?_⟩
  have h := quote_bound ho ha w hw (le_refl 0)
  simp only [zero_mul,sub_zero] at h
  exact (mul_le_of_le_one_left (show 0 ≤ value x w from sq_nonneg _) (by linarith)).trans h

end
end Papers.Subspaces.Grid
