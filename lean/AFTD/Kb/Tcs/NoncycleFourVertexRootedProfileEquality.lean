import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.CutCycleConnectedIntervalComplementPartition
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# noncycle_four_vertex_rooted_profile_equality

Topic: graphs   Node: 5f91cf31b54c

Provenance: helper lemma. Counterexample to a proposed strictness strengthening toward OP-2743, arXiv:2612.00029; computation 50354.

A connected graph on four vertices has no cut vertices and is not isomorphic to the four-cycle, but a root belongs to exactly two connected two-vertex sets; hence the rooted size-profile lower bound can be attained by a noncycle.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Finset

def in1559NoncycleGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.cycleGraph 4 ⊔ SimpleGraph.fromRel (fun u v => u = 1 ∧ v = 3)

private theorem no_extra_on_rooted_pair : ∀ T : Finset (Fin 4), T.card = 2 → 0 ∈ T →
    ¬ (1 ∈ T ∧ 3 ∈ T) := by decide

private theorem same_induced (T : Finset (Fin 4)) (hT : T.card = 2) (hroot : 0 ∈ T) :
    in1559NoncycleGraph.induce (T : Set (Fin 4)) = (SimpleGraph.cycleGraph 4).induce (T : Set (Fin 4)) := by
  have hnone := no_extra_on_rooted_pair T hT hroot
  ext x y
  simp only [in1559NoncycleGraph, SimpleGraph.induce_adj, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro (h | ⟨_, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩)
    · exact h
    · exact False.elim (hnone ⟨hx ▸ x.property, hy ▸ y.property⟩)
    · exact False.elim (hnone ⟨hy ▸ y.property, hx ▸ x.property⟩)
  · exact Or.inl

private theorem cycle_four_rooted_pair_count :
    connected_vertex_subset_count_through_set_of_card (SimpleGraph.cycleGraph 4) {(0 : Fin 4)} 2 = 2 := by
  classical
  unfold connected_vertex_subset_count_through_set_of_card
  let family : Finset (Finset (Fin 4)) := Finset.univ.filter (fun T : Finset (Fin 4) =>
    T.card = 2 ∧ ({(0 : Fin 4)} : Finset (Fin 4)) ⊆ T ∧
    (T = Finset.univ ∨ ∃ p ∈ CycleCut1491.pairs 4,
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

theorem noncycle_four_vertex_rooted_profile_equality :
    in1559NoncycleGraph.Connected ∧ (CycleCut1491.cuts in1559NoncycleGraph).card = 0 ∧
    ¬ Nonempty (in1559NoncycleGraph ≃g SimpleGraph.cycleGraph 4) ∧
    connected_vertex_subset_count_through_set_of_card in1559NoncycleGraph {(0 : Fin 4)} 2 = 2 := by
  have hle : SimpleGraph.cycleGraph 4 ≤ in1559NoncycleGraph := le_sup_left
  have hc : in1559NoncycleGraph.Connected := SimpleGraph.Connected.mono hle ((CycleCut1491.cycle_good 4 (by omega)).1)
  have hcut : ((CycleCut1491.cuts in1559NoncycleGraph).erase (0 : Fin 4)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := Finset.mem_erase.mp hv
    apply ((CycleCut1491.mem_cuts _ _).mp h.2)
    have hle' : (SimpleGraph.cycleGraph 4).induce ({v}ᶜ : Set (Fin 4)) ≤
        in1559NoncycleGraph.induce ({v}ᶜ : Set (Fin 4)) := fun _ _ hxy => hle hxy
    exact SimpleGraph.Connected.mono hle' ((CycleCut1491.cycle_good 4 (by omega)).2 v h.1)
  have hzero : (in1559NoncycleGraph.induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).Connected := by
    have hb := CycleCut1491.band_conn (by omega : 2 ≤ 4) ((1,3) : Fin 4 × Fin 4) (by decide)
    have heq : ((CycleCut1491.band ((1,3) : Fin 4 × Fin 4) : Finset (Fin 4)) : Set (Fin 4)) =
        ({(0 : Fin 4)}ᶜ : Set (Fin 4)) := by
      ext t
      fin_cases t <;> decide
    rw [heq] at hb
    have hle' : (SimpleGraph.cycleGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) ≤
        in1559NoncycleGraph.induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) := fun _ _ hxy => hle hxy
    exact SimpleGraph.Connected.mono hle' hb
  have hcuts : (CycleCut1491.cuts in1559NoncycleGraph).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    by_cases hv0 : v = 0
    · subst v
      exact ((CycleCut1491.mem_cuts _ _).mp hv) hzero
    · have he := Finset.card_eq_zero.mp hcut
      have hv' : v ∈ (CycleCut1491.cuts in1559NoncycleGraph).erase 0 := Finset.mem_erase.mpr ⟨hv0,hv⟩
      simpa [he] using hv'
  refine ⟨hc, hcuts, ?_, ?_⟩
  · intro hiso
    obtain ⟨e⟩ := hiso
    have hcycle : ∀ u a b c : Fin 4, (SimpleGraph.cycleGraph 4).Adj u a →
        (SimpleGraph.cycleGraph 4).Adj u b → (SimpleGraph.cycleGraph 4).Adj u c →
        a ≠ b → a ≠ c → b ≠ c → False := by decide
    have h01 : in1559NoncycleGraph.Adj 1 0 := by
      left
      rw [CycleCut1491.adjacent (by omega)]
      decide
    have h12 : in1559NoncycleGraph.Adj 1 2 := by
      left
      rw [CycleCut1491.adjacent (by omega)]
      decide
    have h13 : in1559NoncycleGraph.Adj 1 3 := by simp [in1559NoncycleGraph]
    exact hcycle (e 1) (e 0) (e 2) (e 3) (e.map_adj_iff.mpr h01) (e.map_adj_iff.mpr h12) (e.map_adj_iff.mpr h13)
      (fun h => by have := e.injective h; contradiction)
      (fun h => by have := e.injective h; contradiction)
      (fun h => by have := e.injective h; contradiction)
  · classical
    calc
      _ = connected_vertex_subset_count_through_set_of_card (SimpleGraph.cycleGraph 4) {(0 : Fin 4)} 2 := by
        unfold connected_vertex_subset_count_through_set_of_card
        apply congrArg Finset.card
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff]
        by_cases h1 : T.card = 2
        · by_cases h2 : (0 : Fin 4) ∈ T
          · simp only [h1,h2,true_and]
            rw [same_induced T h1 h2]
          · simp [h1,h2]
        · simp [h1]
      _ = 2 := cycle_four_rooted_pair_count
