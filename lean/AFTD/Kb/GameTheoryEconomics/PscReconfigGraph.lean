import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SatisfiesPsc

/-!
# psc_reconfig_graph

Topic: social_choice   Node: 766cf9efa332

Provenance: formalization of a published result. Source: arXiv:2612.13647, Section 2

The reconfiguration graph on committees of size k satisfying Proportionality for Solid Coalitions (PSC), where two committees are adjacent if and only if they differ by swapping a single candidate, i.e., |W \ W'| = 1.
-/

/-- The reconfiguration graph of size-k PSC committees where adjacency is given by a single-candidate swap. -/
def psc_reconfig_graph {V C : Type*} [Fintype V] [DecidableEq C]
    (P : V → C → C → Prop) (k : ℕ) :
    SimpleGraph {W : Finset C // W.card = k ∧ satisfies_psc P k W} := {
  Adj := fun W W' => (W.1 \ W'.1).card = 1
  symm := ⟨by
    intro W W' h
    have h1 : (W.1 \ W'.1).card + (W.1 ∩ W'.1).card = W.1.card := Finset.card_sdiff_add_card_inter W.1 W'.1
    have h2 : (W'.1 \ W.1).card + (W'.1 ∩ W.1).card = W'.1.card := Finset.card_sdiff_add_card_inter W'.1 W.1
    rw [Finset.inter_comm] at h2
    have e1 := W.2.1
    have e2 := W'.2.1
    omega⟩
  loopless := ⟨by
    intro W h
    rw [Finset.sdiff_self, Finset.card_empty] at h
    revert h
    decide⟩
}
