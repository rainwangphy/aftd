import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IrrStepChangedAgentStrict
import AFTD.Kb.GameTheoryEconomics.IrrTwoAgentStrictAdjacentTermination
import AFTD.Kb.GameTheoryEconomics.IsAdjacentSwapBid
import AFTD.Kb.GameTheoryEconomics.RoundRobinSequence
import AFTD.Kb.GameTheoryEconomics.IrrStep
import AFTD.Kb.GameTheoryEconomics.PickingSequenceOutcome

/-!
# iterated_round_robin_two_agents_adjacent_swaps_converges

Topic: fair_division   Node: 85f33508c85b

Provenance: original. Related work: arXiv:2610.23040 Conjecture 3.14 (open); the paper proves convergence for n = 2, m = 4 and gives a cycle for n = 3, m = 5. Termination (no infinite run) is the same as reaching a PNE under adjacent swaps, since the dynamics stops exactly there.

Conjecture 3.14 of arXiv:2610.23040: with two agents, m >= 5 goods and additive nonnegative utilities consistent with strict rankings, iterated Round Robin from truthful bids, where at each step an agent with a strictly profitable adjacent swap replaces its bid by a best response among its adjacent swaps, always converges: there is no infinite run.
-/

theorem iterated_round_robin_two_agents_adjacent_swaps_converges (m : ℕ) (hm : 5 ≤ m)
    (pref : Fin 2 → Fin m ≃ Fin m) (v : Fin 2 → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (hcons : ∀ (i : Fin 2) (k l : Fin m), k < l → v i (pref i l) < v i (pref i k)) :
    ¬ ∃ f : ℕ → (Fin 2 → Fin m ≃ Fin m), f 0 = pref ∧
      ∀ t, irr_step v (round_robin_sequence 2 m) is_adjacent_swap_bid (f t) (f (t + 1)) := by
  letI : NeZero m := ⟨by omega⟩
  rintro ⟨f,_,h⟩
  exact irr_two_agent_strict_adjacent_termination m v ⟨f,fun t => irr_step_changed_agent_strict _ _ _ _ _ (h t)⟩
