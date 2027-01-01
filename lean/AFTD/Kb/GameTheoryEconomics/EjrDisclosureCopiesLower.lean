import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureBudget
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureFork
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureSchedule

/-!
# ejr_disclosure_copies_lower

Topic: social_choice   Node: 0f83ef366e9b

Provenance: helper lemma. OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618, 97639, 97691 and 97745.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. A valid plan for a case and a real budget rate b is a coordinatewise nondecreasing function of real time into twelve natural counts. At all t at least zero the total purchase count is at most b times t and each count is at most both its capacity and t times its pair mass. Every pair needs at least one endpoint whose hits are at least the floor of t times the pair mass capped at the pair capacity. Every type needs at least the floor of t times its own weight capped at its total incident capacity. Use q disjoint copies with one independent Boolean case per copy. A compatible family at real total rate B gives plans for every joint vector of cases, one valid plan of rate B in each copy, sharing a total cost at most t times B for all t at least zero. Until time 1/359, strictly excluding that instant, all joint vectors must have identical purchases in each copy. Different copies need not use identical plans. If such a family exists, then the following holds. There exists a natural number r at most q such that 359 times (4q+r) and 200 times (9q−r) are both at most B.
-/

open EJRDisclosureFork

namespace EJRForkCopies

def compatible (q : ℕ) (B : ℝ) : Prop :=
  ∃ F : (Fin q → Bool) → Fin q → ℝ → Counts,
    (∀ w i, valid (w i) B (F w i)) ∧
    (∀ w t, 0 ≤ t → ((∑ i, cost (F w i t) : ℕ) : ℝ) ≤ t * B) ∧
    ∀ w w' i t, 0 ≤ t → t * 359 < 1 → F w i t = F w' i t

def rangeOK (q r : ℕ) (B : ℝ) : Prop :=
  359 * ((q : ℝ) * 4 + r) ≤ B ∧ 200 * ((q : ℝ) * 9 - r) ≤ B

end EJRForkCopies
open EJRForkCopies

theorem forkTwoCosts (x y a b : Counts)
    (hxy : x ≤ y) (ha : y ≤ a) (hb : y ≤ b)
    (h₁ : met true 410 x) (h₂ : met true 360 y)
    (h₃ : met true 359 a) (h₄ : met false 200 b) :
    let u := if y 0 = 0 then 1 else 0
    4 + u ≤ cost a ∧ 9 ≤ cost b + u := by
  intro u
  have zerox1 : x 1 = 0 := h₁.2.1 1 (by decide)
  have zerox3 : x 3 = 0 := h₁.2.1 3 (by decide)
  have zerox4 : x 4 = 0 := h₁.2.1 4 (by decide)
  have zerox6 : x 6 = 0 := h₁.2.1 6 (by decide)
  have zeroy7 : y 7 = 0 := h₂.2.1 7 (by decide)
  have zeroy8 : y 8 = 0 := h₂.2.1 8 (by decide)
  have zeroa10 : a 10 ≤ 0 := h₃.1 10
  have zeroa11 : a 11 ≤ 0 := h₃.1 11
  have zerob7 : b 7 ≤ 0 := h₄.1 7
  have zerob8 : b 8 ≤ 0 := h₄.1 8
  have zerob9 : b 9 ≤ 0 := h₄.1 9
  have oneb0 : b 0 ≤ 1 := h₄.1 0
  have oneb2 : b 2 ≤ 1 := h₄.1 2
  have oneb5 : b 5 ≤ 1 := h₄.1 5
  have testx2 : 1 ≤ max (x 1 + x 2) (x 2 + x 3) := h₁.2.2 2
  have testx5 : 1 ≤ max (x 4 + x 5) (x 5 + x 6) := h₁.2.2 5
  have testy0 : 1 ≤ max (y 6 + y 0 + y 7) (y 0 + y 1 + y 8) := h₂.2.2 0
  have testa7 : 1 ≤ max (a 6 + a 0 + a 7) (a 7 + a 8 + a 10) := h₃.2.2 7
  have testa8 : 1 ≤ max (a 0 + a 1 + a 8) (a 7 + a 8 + a 10) := h₃.2.2 8
  have testa9 : 1 ≤ max (a 3 + a 4 + a 9) (a 9 + a 11) := h₃.2.2 9
  have testb1 : 2 ≤ max (b 0 + b 1 + b 8) (b 1 + b 2) := h₄.2.2 1
  have testb3 : 2 ≤ max (b 2 + b 3) (b 3 + b 4 + b 9) := h₄.2.2 3
  have testb4 : 2 ≤ max (b 3 + b 4 + b 9) (b 4 + b 5) := h₄.2.2 4
  have testb6 : 2 ≤ max (b 5 + b 6) (b 6 + b 0 + b 7) := h₄.2.2 6
  have testb10 : 1 ≤ max (b 7 + b 8 + b 10) (b 10) := h₄.2.2 10
  have testb11 : 1 ≤ max (b 9 + b 11) (b 11) := h₄.2.2 11
  have hit2 : 1 ≤ y 2 := le_trans (show 1 ≤ x 2 by omega) (hxy 2)
  have hit5 : 1 ≤ y 5 := le_trans (show 1 ≤ x 5 by omega) (hxy 5)
  have a2 := hit2.trans (ha 2)
  have a5 := hit5.trans (ha 5)
  have a1 : y 1 ≤ a 1 := ha 1
  have a6 : y 6 ≤ a 6 := ha 6
  have b0 : y 0 ≤ b 0 := hb 0
  have b2 := hit2.trans (hb 2)
  have b5 := hit5.trans (hb 5)
  have outer : 2 ≤ b 1 + b 6 := by omega
  have inner : 2 ≤ b 3 + b 4 := by omega
  have pad : 2 ≤ b 10 + b 11 := by omega
  have mid : 1 ≤ a 3 + a 4 + a 9 := by omega
  by_cases direct : y 0 = 0
  · have side : 2 ≤ a 0 + a 1 + a 6 + a 7 + a 8 := by omega
    have hu : u = 1 := if_pos direct
    unfold cost
    constructor <;> omega
  · have a0 : y 0 ≤ a 0 := ha 0
    have hu : u = 0 := if_neg direct
    unfold cost
    constructor <;> omega

theorem ejr_disclosure_copies_lower (q : ℕ) (B : ℝ) (h : EJRForkCopies.compatible q B) :
    ∃ r : ℕ, r ≤ q ∧ rangeOK q r B := by
  obtain ⟨F, hv, hc, hs⟩ := h
  let W := fun (z : Bool) (_ : Fin q) => z
  let U : Fin q → ℕ := fun i => if F (W true) i (1 / 360) 0 = 0 then 1 else 0
  let A := fun i => cost (F (W true) i (1 / 359))
  let D := fun i => cost (F (W false) i (1 / 200))
  have each (i) : 4 + U i ≤ A i ∧ 9 ≤ D i + U i := by
    let P := fun z => F (W z) i
    have hp (z) : valid z B (P z) := hv (W z) i
    have a := forkPoint P B hp true 410 (by decide)
    have c := forkPoint P B hp true 360 (by decide)
    have d := forkPoint P B hp true 359 (by decide)
    have e := forkPoint P B hp false 200 (by decide)
    norm_num only [Nat.cast_ofNat] at a c d e
    have cross : P true (1 / 360) ≤ P false (1 / 200) := by
      have eq : P true (1 / 360) = P false (1 / 360) :=
        hs _ _ i _ (by norm_num) (by norm_num)
      rw [eq]
      exact (hp false).1 (by norm_num)
    have h1 : P true (1 / 410) ≤ P true (1 / 360) := (hp true).1 (by norm_num)
    have h2 : P true (1 / 360) ≤ P true (1 / 359) := (hp true).1 (by norm_num)
    exact forkTwoCosts _ _ _ _ h1 h2 cross a.1 c.1 d.1 e.1
  let r := ∑ i, U i
  have hq : r ≤ q := by
    have h : ∑ i, U i ≤ ∑ _ : Fin q, 1 :=
      Finset.sum_le_sum fun i _ => by dsimp [U]; split <;> decide
    simpa [r] using h
  have ha : q * 4 + r ≤ ∑ i, A i := by
    have s : (∑ i, (4 + U i)) ≤ ∑ i, A i := Finset.sum_le_sum fun i _ => (each i).1
    simpa [r, Finset.sum_add_distrib] using s
  have hd : q * 9 ≤ (∑ i, D i) + r := by
    have s : (∑ _ : Fin q, 9) ≤ ∑ i, (D i + U i) := Finset.sum_le_sum fun i _ => (each i).2
    simpa [r, Finset.sum_add_distrib] using s
  refine ⟨r, hq, ?_, ?_⟩
  · have h1 : (q : ℝ) * 4 + r ≤ ↑(∑ i, A i) := by exact_mod_cast ha
    have h2 : (↑(∑ i, A i) : ℝ) ≤ 1 / 359 * B := hc (W true) _ (by norm_num)
    linarith only [h1, h2]
  · have h1 : (q : ℝ) * 9 ≤ ↑(∑ i, D i) + (r : ℝ) := by exact_mod_cast hd
    have h2 : (↑(∑ i, D i) : ℝ) ≤ 1 / 200 * B := hc (W false) _ (by norm_num)
    linarith only [h1, h2]
