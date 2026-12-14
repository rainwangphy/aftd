import AFTD.Prelude
import AFTD.Kb.Tcs.IsSteinerTripleSystem

/-!
# is_steiner_triple_system_singleton

Topic: combinatorics   Node: a5ed4de05c44

Provenance: helper lemma. folklore

Given a type α with decidable equality and a 3-element finset V of α, the singleton family {V} is a Steiner triple system on V.
-/

/-- For any 3-element set V, {V} is a Steiner triple system on V. -/
theorem is_steiner_triple_system_singleton {α : Type*} [DecidableEq α]
    (V : Finset α) (hV : V.card = 3) :
    is_steiner_triple_system V {V} := by
  unfold is_steiner_triple_system
  constructor
  · intro b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    exact ⟨by intro x hx; exact hx, hV⟩
  · intro u hu v hv huv
    refine ⟨V, ?_, ?_⟩
    · exact ⟨Finset.mem_singleton.mpr rfl, hu, hv⟩
    · intro b hb
      exact Finset.mem_singleton.mp hb.1
