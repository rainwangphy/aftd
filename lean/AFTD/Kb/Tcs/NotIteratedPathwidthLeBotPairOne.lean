import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedPathwidthLe

/-!
# not_iterated_pathwidth_le_bot_pair_one

Topic: graphs   Node: 04858b010121

Provenance: helper lemma. arXiv:2612.04784 Section 1.1

Sanity lemma: the edgeless graph on two vertices does not have iterated pathwidth at most 1; that is, not iterated_pathwidth_le (⊥ : SimpleGraph (Fin 2)) 1 Finset.univ.
-/

/-- Sanity lemma: the edgeless graph on two vertices does not have iterated pathwidth at most 1. -/
theorem not_iterated_pathwidth_le_bot_pair_one :
    ¬ iterated_pathwidth_le (⊥ : SimpleGraph (Fin 2)) 1 Finset.univ := by
  intro h
  unfold iterated_pathwidth_le at h
  rcases h with ⟨-, hcard⟩ | ⟨N, bag, -, -, hver, -, hbags⟩
  · simp at hcard
  · have hv : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ _
    rcases hver 0 hv with ⟨t, ht⟩
    have hb := hbags t
    unfold iterated_pathwidth_le at hb
    have hc := hb.2
    have : bag t = ∅ := Finset.card_eq_zero.mp hc
    rw [this] at ht
    exact Finset.notMem_empty _ ht
