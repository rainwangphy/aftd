import AFTD.Prelude
import AFTD.Kb.Tcs.TightPathEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tight_path_edge_card

Topic: combinatorics   Node: 804e6b6d6906

Provenance: helper lemma. arXiv:2612.37026, Section 1, p. 3

If v : Fin (n + k - 1) → Fin N is strictly monotone, then for each i : Fin n, the i-th edge of the tight monotone path has cardinality k.
-/

/-- The cardinality of the i-th edge of a strictly monotone tight path is k. -/
lemma tight_path_edge_card {n k N : ℕ} (v : Fin (n + k - 1) → Fin N) (hv : StrictMono v) (i : Fin n) :
    (tight_path_edge v i).card = k := by
  unfold tight_path_edge
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    apply Fin.ext
    have h' : v ⟨i.val + j₁.val, by omega⟩ = v ⟨i.val + j₂.val, by omega⟩ := h
    have hval := hv.injective h'
    simpa using congrArg Fin.val hval
