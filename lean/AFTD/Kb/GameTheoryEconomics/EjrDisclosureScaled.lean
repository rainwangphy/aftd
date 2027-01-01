import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureCopies
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureBudget
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureFork
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureSchedule
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_disclosure_scaled

Topic: social_choice   Node: 12693de7cf37

Provenance: original. Related work: OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618, 97639, 97691 and 97745.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. A valid plan for a case and a real budget rate b is a coordinatewise nondecreasing function of real time into twelve natural counts. At all t at least zero the total purchase count is at most b times t and each count is at most both its capacity and t times its pair mass. Every pair needs at least one endpoint whose hits are at least the floor of t times the pair mass capped at the pair capacity. Every type needs at least the floor of t times its own weight capped at its total incident capacity. Call a real number δ sufficient if for every natural q and any nonincreasing list of q strictly positive real scale factors s there exist a common real local bound b and a family of plans. In each of the 2^q possible vectors of Boolean cases give one plan per copy, valid at local rate b for that case. At global time t≥0 evaluate each plan at its local time t times its scale factor. If two case vectors agree in all copies whose local time has reached 1/359, their counts must agree in every copy then. In each vector the total cost at any such t must be at most 1790 times the sum of the scale factors times t plus δ. Then δ is sufficient if and only if δ ≥ 5/359.
-/

open EJRDisclosureFork EJRForkCopies

namespace EJRForkScale

def fits (δ : ℝ) :=
  ∀ (q : ℕ) (s : Fin q → ℝ), (∀ i, 0 < s i) → Antitone s →
    ∃ (b : ℝ) (F : (Fin q → Bool) → Fin q → ℝ → Counts),
      (∀ w i, valid (w i) b (F w i)) ∧
      (∀ w v t, 0 ≤ t → (∀ i, 1 ≤ t * s i * 359 → w i = v i) →
        ∀ i, F w i (t * s i) = F v i (t * s i)) ∧
      ∀ w t, 0 ≤ t →
        (↑(∑ i, cost (F w i (t * s i))) : ℝ) ≤ 1790 * (∑ i, s i) * t + δ

def sign (n : ℕ) : ℝ := if n % 2 = 0 then 1 else -1

end EJRForkScale
open EJRForkScale

theorem forkAlt (q : ℕ) (f : Fin q → ℝ) (u : ℝ)
    (hn : 0 ≤ u) (h : ∀ i, 0 ≤ f i ∧ f i ≤ u) (hf : Antitone f) :
    let a := ∑ i : Fin q, EJRForkScale.sign i.val * f i
    0 ≤ a ∧ a ≤ u := by
  induction q generalizing u with
  | zero => simp [hn]
  | succ q ih =>
    have sub := ih (fun i => f i.succ) (f 0) (h 0).1
      (fun i => ⟨(h i.succ).1, hf (Fin.zero_le i.succ)⟩)
      (fun _ _ hij => hf (Fin.succ_le_succ_iff.mpr hij))
    have he (i : Fin q) : EJRForkScale.sign i.succ.val = - EJRForkScale.sign i.val := by
      simp only [EJRForkScale.sign, Fin.val_succ]
      split_ifs <;> first | omega | norm_num
    have step : (∑ i : Fin (q+1), EJRForkScale.sign i.val * f i) =
        f 0 - ∑ i : Fin q, EJRForkScale.sign i.val * f i.succ := by
      rw [Fin.sum_univ_succ]
      simp_rw [he, neg_mul, Finset.sum_neg_distrib]
      rw [show EJRForkScale.sign (0 : Fin (q+1)).val = 1 by simp [EJRForkScale.sign],
        one_mul, sub_eq_add_neg]
    change 0 ≤ (∑ i : Fin (q+1), EJRForkScale.sign i.val * f i) ∧ _ ≤ u
    rw [step]
    exact ⟨sub_nonneg.mpr sub.2, (sub_le_self _ sub.1).trans (h 0).2⟩

theorem forkScalePoint (n : ℕ) (z : Bool) (t : ℝ) (ht : 0 ≤ t) :
    (cost (repPlan (decide (n % 2 = 0)) z (repStage t)) : ℝ) * 7180 ≤
      1790 * t * 7180 + EJRForkScale.sign n * (if 3 ≤ repStage t then 100 else 0) -
        EJRForkScale.sign n * (if 4 ≤ repStage t then 459 else 0) := by
  let a (j : Fin 8) : ℕ := if 3 ≤ j then 100 else 0
  let d (j : Fin 8) : ℕ := if 4 ≤ j then 459 else 0
  have finite : ∀ b z j,
      (cost (repPlan b z j) * 7180 + (if b then d j else a j)) * repHi j ≤
        1790 * 7180 + (if b then a j else d j) * repHi j := by decide +kernel
  let j := repStage t
  rcases (repTime t ht).1 with e | lower
  · have hc : ∀ b z i, repHi i = 0 → cost (repPlan b z i) = 0 ∧ i < 3 ∧ i < 4 := by
      decide +kernel
    obtain ⟨zero,h₁,h₂⟩ := hc (decide (n % 2 = 0)) z _ e
    rw [zero, if_neg (not_le.mpr h₁), if_neg (not_le.mpr h₂)]
    simp
    positivity
  have pos : (0 : ℝ) < repHi j := by
    by_contra! hp
    have : t * repHi j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hp
    have : 1 ≤ t * repHi j := lower
    linarith
  have aux (b : Bool) :
      (cost (repPlan b z j) : ℝ) * 7180 + ↑(if b then d j else a j) ≤
        1790 * t * 7180 + ↑(if b then a j else d j) := by
    have h : ((cost (repPlan b z j) : ℝ) * 7180 + ↑(if b then d j else a j)) * repHi j ≤
        1790 * 7180 + ↑(if b then a j else d j) * repHi j := by exact_mod_cast finite b z j
    apply (mul_le_mul_iff_left₀ pos).mp
    have hl : 1 ≤ t * repHi j := lower
    linarith only [h, hl]
  by_cases h : n % 2 = 0
  · have u := aux true
    simp [a, d, j] at u
    simp [EJRForkScale.sign, h]
    linarith only [u]
  · have u := aux false
    simp [a, d, j] at u
    simp [EJRForkScale.sign, h]
    split_ifs at u ⊢ <;> linarith only [u]

theorem forkScaleUp {δ : ℝ} (hδ : 5 / 359 ≤ δ) : EJRForkScale.fits δ := by
  intro q s hs hs'
  let R := fun i : Fin q => decide (i.val % 2 = 0)
  let F := fun (w : Fin q → Bool) (i : Fin q) (u : ℝ) => repPlan (R i) (w i) (repStage u)
  refine ⟨2000, F, fun w i => repWorks _ _, ?_, ?_⟩
  · intro w v t _ agree i
    change repPlan (R i) (w i) _ = repPlan (R i) (v i) _
    by_cases h : 1 ≤ t * s i * 359
    · rw [agree i h]
    have hh := repSame (R i) (t * s i) (lt_of_not_ge h)
    cases w i <;> cases v i
    · rfl
    · exact hh.symm
    · exact hh
    · rfl
  intro w t ht
  let f := fun (j : Fin 8) (a : ℝ) (i : Fin q) => if j ≤ repStage (t * s i) then a else 0
  have alt (j : Fin 8) (a : ℝ) (ha : 0 ≤ a) :
      let p := ∑ i : Fin q, EJRForkScale.sign i.val * f j a i
      0 ≤ p ∧ p ≤ a := by
    refine forkAlt q _ a ha (fun i => ?_) ?_
    · unfold f
      split <;> simp [ha]
    · intro i k hik
      have h := repInc (mul_le_mul_of_nonneg_left (hs' hik) ht)
      unfold f
      split_ifs with h₁ h₂ <;> first | exact le_rfl | exact ha | exact (h₂ (h₁.trans h)).elim
  have h₁ := (alt 3 100 (by norm_num)).2
  have h₂ := (alt 4 459 (by norm_num)).1
  have bound :
      (∑ i, (cost (F w i (t * s i)) : ℝ) * 7180) ≤
        ∑ i, (1790 * (t * s i) * 7180 + EJRForkScale.sign i.val * f 3 100 i -
          EJRForkScale.sign i.val * f 4 459 i) :=
    Finset.sum_le_sum fun i _ => forkScalePoint _ _ _ (mul_nonneg ht (hs i).le)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at bound
  rw [Nat.cast_sum]
  linarith only [bound, h₁, h₂, hδ]

theorem ejr_disclosure_scaled (δ : ℝ) : EJRForkScale.fits δ ↔ 5 / 359 ≤ δ := by
  refine ⟨?_, forkScaleUp⟩
  intro hf
  obtain ⟨b, F, ok, same, budget⟩ := hf 1 (fun _ => 1) (by intro i; exact one_pos)
    (by intro i j _; exact le_rfl)
  let W := fun (z : Bool) (_ : Fin 1) => z
  let P := fun z => F (W z) 0
  have good (z) : valid z b (P z) := ok (W z) 0
  have a := forkPoint P b good true 410 (by decide)
  have c := forkPoint P b good true 360 (by decide)
  have d := forkPoint P b good true 359 (by decide)
  have e := forkPoint P b good false 200 (by decide)
  norm_num only [Nat.cast_ofNat] at a c d e
  have cross : P true (1 / 360) ≤ P false (1 / 200) := by
    have eq : P true (1 / 360) = P false (1 / 360) := by
      simpa [P] using same (W true) (W false) (1 / 360) (by norm_num)
        (by intro i h; norm_num at h) 0
    rw [eq]
    exact (good false).1 (by norm_num)
  have h₁ : P true (1 / 410) ≤ P true (1 / 360) := (good true).1 (by norm_num)
  have h₂ : P true (1 / 360) ≤ P true (1 / 359) := (good true).1 (by norm_num)
  have costP (z : Bool) (t : ℝ) (ht : 0 ≤ t) :
      (cost (P z t) : ℝ) ≤ 1790 * t + δ := by
    simpa [P] using budget (W z) t ht
  rcases ejr_disclosure_fork _ _ _ _ h₁ h₂ cross a.1 c.1 d.1 e.1 with h | h
  · have hu : 5 ≤ cost (P true (1/359)) := by omega
    have hv : (5 : ℝ) ≤ cost (P true (1/359)) := by exact_mod_cast hu
    linarith only [hv, costP true (1/359) (by norm_num)]
  · have hu : 9 ≤ cost (P false (1/200)) := by omega
    have hv : (9 : ℝ) ≤ cost (P false (1/200)) := by exact_mod_cast hu
    linarith only [hv, costP false (1/200) (by norm_num)]
