import AFTD.Prelude
import AFTD.Kb.Tcs.MixedStarCliqueAvoidable
import AFTD.Kb.Tcs.ColoredClique

/-!
# mixed_star_clique_avoidable_empty_family

Topic: combinatorics   Node: 9e24578ecfad

Provenance: helper lemma. sanity lemma for mixed_star_clique_avoidable

Sanity check: with no forbidden coloured clique and a nonempty clique palette, every host graph is mixed star-clique avoidable (give every edge a clique-palette colour).
-/

theorem mixed_star_clique_avoidable_empty_family {p : ℕ} {V C_B : Type*} (t : Fin p → ℕ)
    (G : SimpleGraph V) (c : C_B) :
    mixed_star_clique_avoidable t (∅ : Set (ColoredClique C_B)) G := by
  refine ⟨fun _ => Sum.inr c, ?_, ?_⟩
  · intro i v
    simp
  · intro pat hpat
    exact absurd hpat (Set.notMem_empty _)
