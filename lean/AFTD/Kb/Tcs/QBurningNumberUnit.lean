import AFTD.Prelude
import AFTD.Kb.Tcs.QBurningNumber

/-!
# q_burning_number_unit

Topic: graphs   Node: 4b712dcb0c0e

Provenance: helper lemma. arXiv:2612.02839 Section 2

For any simple graph G on the single-vertex type Unit and any positive integer parameter q, the q-burning number of G is equal to 1.
-/

/-- The q-burning number of a single-vertex graph is 1. -/
theorem q_burning_number_unit (G : SimpleGraph Unit) (q : ℕ+) : q_burning_number G q = 1 := by
  have h1 : 1 ∈ { t : ℕ | ∃ x : Fin t → Fin q → Unit, ∀ v : Unit, ∃ (s : Fin t) (j : Fin q), G.edist (x s j) v ≤ (t - 1 - s.val : ℕ∞) } := by
    dsimp
    refine ⟨fun _ _ => (), fun v => ?_⟩
    refine ⟨0, ⟨0, q.pos⟩, ?_⟩
    have hv : () = v := Subsingleton.elim () v
    rw [← hv, SimpleGraph.edist_self]
    exact bot_le
  have h0 : 0 ∉ { t : ℕ | ∃ x : Fin t → Fin q → Unit, ∀ v : Unit, ∃ (s : Fin t) (j : Fin q), G.edist (x s j) v ≤ (t - 1 - s.val : ℕ∞) } := by
    intro ⟨x, hx⟩
    obtain ⟨s, j, _⟩ := hx ()
    exact Fin.elim0 s
  change sInf { t : ℕ | ∃ x : Fin t → Fin q → Unit, ∀ v : Unit, ∃ (s : Fin t) (j : Fin q), G.edist (x s j) v ≤ (t - 1 - s.val : ℕ∞) } = 1
  apply le_antisymm
  · apply csInf_le
    · exact OrderBot.bddBelow _
    · exact h1
  · apply le_csInf
    · exact ⟨1, h1⟩
    · intro b hb
      by_contra! h
      have : b = 0 := by omega
      subst this
      exact h0 hb
