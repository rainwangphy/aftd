import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.CutCycleConnectedIntervalComplementPartition

/-!
# cycle_six_disproves_two_root_cardinality_bound

Topic: graphs   Node: 479fe2b7fb52

Provenance: helper lemma. Counterexample to a proposed two-root extension toward OP-2743, arXiv:2612.00029; computation 50281.

The six-cycle is connected and has no cut vertices away from root zero; vertex three is not a cut vertex, but only two connected four-vertex sets contain both zero and three. Hence the proposed two-root lower bound of three fails.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Finset

theorem cycle_six_disproves_two_root_cardinality_bound :
    let G := SimpleGraph.cycleGraph 6
    G.Connected ∧ ((CycleCut1491.cuts G).erase (0 : Fin 6)).card = 0 ∧
    (3 : Fin 6) ∉ CycleCut1491.cuts G ∧
    connected_vertex_subset_count_through_set_of_card G {(0 : Fin 6), 3} 4 = 2 := by
  dsimp only
  have hcut : ((CycleCut1491.cuts (SimpleGraph.cycleGraph 6)).erase (0 : Fin 6)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := Finset.mem_erase.mp hv
    exact ((CycleCut1491.mem_cuts _ _).mp h.2) ((CycleCut1491.cycle_good 6 (by omega)).2 v h.1)
  refine ⟨(CycleCut1491.cycle_good 6 (by omega)).1, hcut, ?_, ?_⟩
  · intro hm
    exact ((CycleCut1491.mem_cuts _ _).mp hm) ((CycleCut1491.cycle_good 6 (by omega)).2 3 (by decide))
  ·
    classical
    unfold connected_vertex_subset_count_through_set_of_card
    let family : Finset (Finset (Fin 6)) := Finset.univ.filter (fun T : Finset (Fin 6) =>
      T.card = 4 ∧ ({(0 : Fin 6), 3} : Finset (Fin 6)) ⊆ T ∧
      (T = Finset.univ ∨ ∃ p ∈ CycleCut1491.pairs 6,
        T = CycleCut1491.band p ∨ T = (CycleCut1491.band p)ᶜ))
    calc
      _ = family.card := by
        apply congrArg Finset.card
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, family]
        rw [CycleCut1491.characterize (by omega)]
      _ = 2 := by
        dsimp [family, CycleCut1491.pairs, CycleCut1491.band]
        decide
