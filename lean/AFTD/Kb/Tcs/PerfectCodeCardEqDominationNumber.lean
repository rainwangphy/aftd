import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.SimpleGraphDominationNumber
import AFTD.Kb.Tcs.IsPerfectCodeIsDominating
import AFTD.Kb.Tcs.DominatingSetCardGeOfIsPerfectCode
import AFTD.Kb.Tcs.SimpleGraphIsDominating

/-!
# perfect_code_card_eq_domination_number

Topic: graphs   Node: 059a6598755b

Provenance: formalization of a published result. Source: arXiv:2611.41121 Proposition 2 (Maximum Edge Repair Costs of Perfect Codes in Graphs)

Every perfect code C of a finite simple graph G has cardinality equal to the domination number of G.
-/

/-- The cardinality of every perfect code of a finite simple graph equals the domination number of the graph. -/
theorem perfect_code_card_eq_domination_number {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset V) (hC : is_perfect_code G (C : Set V)) :
    C.card = simple_graph_domination_number G := by
  have hC_dom : simple_graph_is_dominating G (C : Set V) :=
    is_perfect_code_is_dominating G (C : Set V) hC
  apply le_antisymm
  · unfold simple_graph_domination_number
    have hne : {k | ∃ S : Finset V, simple_graph_is_dominating G ↑S ∧ S.card = k}.Nonempty :=
      ⟨C.card, C, hC_dom, rfl⟩
    have hmem := Nat.sInf_mem hne
    rcases hmem with ⟨S, hS, hcard⟩
    rw [← hcard]
    exact dominating_set_card_ge_of_is_perfect_code G C S hC hS
  · unfold simple_graph_domination_number
    apply Nat.sInf_le
    exact ⟨C, hC_dom, rfl⟩
