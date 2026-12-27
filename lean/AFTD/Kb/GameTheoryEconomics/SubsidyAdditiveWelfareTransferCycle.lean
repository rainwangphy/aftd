import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subsidy_additive_welfare_transfer_cycle

Topic: fair_division   Node: 9abcb7b2bb8a

Provenance: original. Related work: OP-4525, IN-2862. Counterexample to termination of maximum-gain transfers with next welfare maximized, experiments 81095 and 81127.

There exist six additive agents with individual good values between zero and one on eight goods, six complete assignments σ indexed cyclically modulo six, and a single permutation π of the six bundle labels, with the following properties. At every step t, π attains the maximum permutation welfare seven. An assignment d of the six agents to labels omitting label a and duplicating a different label b has welfare 49/6. Every assignment with one omission and one duplication, allowing the labels to coincide, has welfare at most 49/6 and equality forces the same ordered pair of labels. Multiplicities are expressed by summing arbitrary real functions of the label. Moving one specified good from b to a gives the next state. Moving any other good of b to a instead gives permutation welfare at most 41/6 for every permutation. The labels, good and duplicate assignment can depend on t.
-/

set_option maxHeartbeats 1800000
namespace SubsidyWelfareLoop
open Finset
def state : Fin 6 → Fin 8 → Fin 6 :=
  ![![0,1,2,3,4,5,4,5],![0,1,2,3,4,5,0,5],![0,1,2,3,4,5,0,1],![0,1,2,3,4,5,2,1],![0,1,2,3,4,5,2,3],![0,1,2,3,4,5,4,3]]
def asset : Fin 6 → Fin 8 → ℕ :=
  ![![0,0,5,6,1,0,6,3],![0,0,0,5,6,1,3,6],![1,0,0,0,5,6,6,3],![6,1,0,0,0,5,3,6],![5,6,1,0,0,0,6,3],![0,5,6,1,0,0,3,6]]
def moved : Fin 6 → Fin 8 := ![6,7,6,7,6,7]
def other : Fin 6 → Fin 8 := ![4,5,0,1,2,3]
def donor (t : Fin 6) := t+4
def alt (t : Fin 6) := Function.update (state t) (other t) t
def d (t i : Fin 6) : Fin 6 := t + (![3,4,4,5,1,2] : Fin 6 → Fin 6) (i-t)
def u (t i : Fin 6) : ℕ := ![3,2,4,6,5,4] (i-t)
def q (t j : Fin 6) : ℕ := ![0,1,2,3,7,5] (j-t)
def row (t i : Fin 6) : ℕ := ![6,5,6,8,6,5] (i-t)
def col (t j : Fin 6) : ℕ := ![1,0,1,0,0,3] (j-t)
def perm : Equiv.Perm (Fin 6) :=
  ⟨fun i => i+3,fun i => i+3,by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
def w (s : Fin 8 → Fin 6) (i j : Fin 6) := ∑ g ∈ bundle_of s j, asset i g
noncomputable def W (s : Fin 8 → Fin 6) (f : Fin 6 → Fin 6) : ℝ :=
  ∑ i, ∑ g ∈ bundle_of s (f i), (asset i g : ℝ) / 6
theorem steps (t : Fin 6) : t ≠ donor t ∧ state t (moved t) = donor t ∧
    state (t+1) = Function.update (state t) (moved t) t := by
  have h : ∀ k, k ≠ donor k ∧ state k (moved k) = donor k ∧
      ∀ e, state (k+1) e = Function.update (state k) (moved k) k e := by decide
  exact ⟨(h t).1,(h t).2.1,funext (h t).2.2⟩
theorem counts (t : Fin 6) (r : Fin 6 → ℝ) :
    (∑ i, r (d t i)) + r t = (∑ i, r i) + r (donor t) := by
  fin_cases t <;> simp [Fin.sum_univ_succ, d, donor] <;> ring
theorem dual : ∀ t i j, w (state t) i j ≤ u t i + q t j := by decide
theorem otherDual : ∀ t i j, w (alt t) i j ≤ row t i + col t j := by decide
theorem totals : ∀ t, (∑ i, u t i) + (∑ j, q t j) = 42 ∧
    (∑ i, row t i) + (∑ j, col t j) = 41 ∧
    (∑ i, w (state t) i (perm i)) = 42 ∧ (∑ i, w (state t) i (d t i)) = 49 := by
  simp only [Fin.sum_univ_succ]
  decide
theorem realW (s : Fin 8 → Fin 6) (f : Fin 6 → Fin 6) :
    W s f * 6 = ((∑ i, w s i (f i) : ℕ) : ℝ) := by
  simp only [W,w,← Finset.sum_div,Nat.cast_sum]
  ring
theorem bound (s : Fin 8 → Fin 6) (U Q : Fin 6 → ℕ) (c : ℕ)
    (dualB : ∀ i j, w s i j ≤ U i + Q j)
    (tot : (∑ i, U i) + (∑ i, Q i) = c)
    (x y : Fin 6) (f : Fin 6 → Fin 6)
    (hf : ∀ r : Fin 6 → ℝ, (∑ i, r (f i)) + r x = (∑ i, r i) + r y) :
    W s f * 6 + Q x ≤ (c : ℝ) + Q y := by
  rw [realW, ← tot, Nat.cast_add]
  have h := sum_le_sum (s := univ) fun i _ => dualB i (f i)
  rw [sum_add_distrib] at h
  have hh : ((∑ i, w s i (f i) : ℕ) : ℝ) ≤ ((∑ i, U i : ℕ) : ℝ) +
      ((∑ i, Q (f i) : ℕ) : ℝ) := by exact_mod_cast h
  have he := hf (fun j => (Q j : ℝ))
  simp only [Nat.cast_sum] at hh ⊢
  linarith only [hh,he]
theorem actual (t : Fin 6) : W (state t) perm = 7 ∧ W (state t) (d t) = 49 / 6 := by
  have h := realW (state t) perm
  have g := realW (state t) (d t)
  rw [(totals t).2.2.1] at h
  rw [(totals t).2.2.2] at g
  norm_num at h g
  constructor <;> linarith only [h,g]
theorem ordinary (t : Fin 6) (ρ : Equiv.Perm (Fin 6)) : W (state t) ρ ≤ 7 := by
  have h := bound _ _ _ _ (dual t) (totals t).1 0 0 ρ (fun r => by rw [Equiv.sum_comp ρ r])
  norm_num at h
  linarith only [h]
theorem best (t x y : Fin 6) (f : Fin 6 → Fin 6)
    (hf : ∀ r : Fin 6 → ℝ, (∑ i, r (f i)) + r x = (∑ i, r i) + r y) :
    W (state t) f ≤ 49 / 6 ∧ (W (state t) f = 49 / 6 → x = t ∧ y = donor t) := by
  have h := bound _ _ _ _ (dual t) (totals t).1 x y f hf
  norm_num at h
  have hq : (q t y : ℝ) ≤ 7 := by exact_mod_cast (show ∀ k j, q k j ≤ 7 by decide) t y
  have hx : (0:ℝ) ≤ q t x := by positivity
  refine ⟨by linarith only [h,hq,hx],?_⟩
  intro eq
  have cl : ∀ k a b, q k a = 0 → q k b = 7 → a = k ∧ b = donor k := by decide
  have z : (q t x : ℝ) = 0 := by linarith only [h,hq,hx,eq]
  have m : (q t y : ℝ) = 7 := by linarith only [h,hq,hx,eq]
  exact cl t x y (by exact_mod_cast z) (by exact_mod_cast m)
theorem alternate (t : Fin 6) (g : Fin 8) (hg : state t g = donor t) (hne : g ≠ moved t)
    (ρ : Equiv.Perm (Fin 6)) : W (Function.update (state t) g t) ρ ≤ 41/6 := by
  have e : g = other t := (show ∀ k x, state k x = donor k → x ≠ moved k → x = other k
    by decide) t g hg hne
  rw [e]
  have h := bound _ _ _ _ (otherDual t) (totals t).2.1 0 0 ρ
    (fun r => by rw [Equiv.sum_comp ρ r])
  change W (alt t) ρ ≤ 41/6
  norm_num at h
  linarith only [h]
end SubsidyWelfareLoop

theorem subsidy_additive_welfare_transfer_cycle :
    ∃ (v : Fin 6 → Fin 8 → ℝ) (σ : Fin 6 → Fin 8 → Fin 6) (e : Fin 6 → Fin 8)
      (a b : Fin 6 → Fin 6) (d : Fin 6 → Fin 6 → Fin 6) (π : Equiv.Perm (Fin 6)),
      (∀ i g, 0 ≤ v i g ∧ v i g ≤ 1) ∧
      (∀ t, a t ≠ b t ∧ σ t (e t) = b t ∧ σ (t+1) = Function.update (σ t) (e t) (a t)) ∧
      (∀ t (r : Fin 6 → ℝ), (∑ i, r (d t i)) + r (a t) = (∑ i, r i) + r (b t)) ∧
      let W := fun (s : Fin 8 → Fin 6) (f : Fin 6 → Fin 6) =>
        ∑ i, ∑ g ∈ bundle_of s (f i), v i g
      (∀ t, W (σ t) π = 7 ∧ W (σ t) (d t) = 49/6) ∧
      (∀ t (ρ : Equiv.Perm (Fin 6)), W (σ t) ρ ≤ 7) ∧
      (∀ t (x y : Fin 6) (f : Fin 6 → Fin 6),
        (∀ r : Fin 6 → ℝ, (∑ i, r (f i)) + r x = (∑ i, r i) + r y) →
        W (σ t) f ≤ 49/6 ∧ (W (σ t) f = 49/6 → x = a t ∧ y = b t)) ∧
      ∀ t g, σ t g = b t → g ≠ e t → ∀ ρ : Equiv.Perm (Fin 6),
        W (Function.update (σ t) g (a t)) ρ ≤ 41/6 := by
  refine ⟨fun i g => (SubsidyWelfareLoop.asset i g : ℝ) / 6, SubsidyWelfareLoop.state,
    SubsidyWelfareLoop.moved, id, SubsidyWelfareLoop.donor, SubsidyWelfareLoop.d,
    SubsidyWelfareLoop.perm, ?_, SubsidyWelfareLoop.steps, SubsidyWelfareLoop.counts,
    SubsidyWelfareLoop.actual, SubsidyWelfareLoop.ordinary, SubsidyWelfareLoop.best,
    SubsidyWelfareLoop.alternate⟩
  intro i g
  have h : (SubsidyWelfareLoop.asset i g : ℝ) ≤ 6 := by
    exact_mod_cast (show ∀ j x, SubsidyWelfareLoop.asset j x ≤ 6 by decide) i g
  exact ⟨by positivity,by linarith only [h]⟩
