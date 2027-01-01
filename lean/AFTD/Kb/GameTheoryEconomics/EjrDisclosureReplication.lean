import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureCopies
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureCopiesLower

/-!
# ejr_disclosure_replication

Topic: social_choice   Node: 7c7bcb906c71

Provenance: helper lemma. OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618, 97639, 97691 and 97745.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. A valid plan for a case and a real budget rate b is a coordinatewise nondecreasing function of real time into twelve natural counts. At all t at least zero the total purchase count is at most b times t and each count is at most both its capacity and t times its pair mass. Every pair needs at least one endpoint whose hits are at least the floor of t times the pair mass capped at the pair capacity. Every type needs at least the floor of t times its own weight capped at its total incident capacity. Use q disjoint copies with one independent Boolean case per copy. A compatible family at real total rate B gives plans for every joint vector of cases, one valid plan of rate B in each copy, sharing a total cost at most t times B for all t at least zero. Until time 1/359, strictly excluding that instant, all joint vectors must have identical purchases in each copy. Different copies need not use identical plans. At the original total rate 1790q a compatible family exists if and only if q differs from one.
-/

open EJRDisclosureFork EJRForkCopies

theorem ejr_disclosure_replication (q : ℕ) :
    EJRForkCopies.compatible q (1790 * q) ↔ q ≠ 1 := by
  rw [ejr_disclosure_copies]
  constructor
  · rintro ⟨r, hr, hl, hu⟩ rfl
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · norm_num at hu
    · norm_num at hl
  · intro hn
    refine ⟨q / 2, by omega, ?_, ?_⟩
    · have h : 359 * (q * 4 + q / 2) ≤ 1790 * q := by omega
      have a : (359 : ℝ) * ((q : ℝ) * 4 + ↑(q / 2 : ℕ)) ≤ 1790 * q := by exact_mod_cast h
      exact a
    · have h : 200 * (q * 9) ≤ 1790 * q + 200 * (q / 2) := by omega
      have a : (200 : ℝ) * ((q : ℝ) * 9) ≤ 1790 * q + 200 * ↑(q / 2 : ℕ) := by exact_mod_cast h
      linarith only [a]
