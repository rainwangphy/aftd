import AFTD.Prelude
import AFTD.Kb.Tcs.TightPathEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tight_monotone_path_colors

Topic: combinatorics   Node: 94aa82beb495

Provenance: formalization of a published result. Source: arXiv:2612.37026, Section 1, p. 3

Given a coloring c : { e : Finset (Fin N) // e.card = k } → Fin q defined on the subtype of k-element subsets of Fin N, and a strictly monotone sequence v : Fin (n + k - 1) → Fin N with proof hv : StrictMono v that ensures each edge tight_path_edge v i has cardinality k, tight_monotone_path_colors c v hv is the Finset of colors in Fin q assigned by c to the n edges of the tight monotone path.
-/

/-- The set of colors appearing on the edges of a tight monotone path under a coloring. -/
def tight_monotone_path_colors {n k N q : ℕ} (c : { e : Finset (Fin N) // e.card = k } → Fin q)
    (v : Fin (n + k - 1) → Fin N) (hv : StrictMono v) : Finset (Fin q) := Finset.univ.image (fun i : Fin n => c ⟨tight_path_edge v i, by
    rw [tight_path_edge, Finset.card_image_of_injective]
    · exact Finset.card_fin k
    · intro x y hxy
      have h1 := hv.injective hxy
      have h2 : (⟨i.val + x.val, by omega⟩ : Fin (n + k - 1)).val = (⟨i.val + y.val, by omega⟩ : Fin (n + k - 1)).val :=
        congr_arg Fin.val h1
      ext
      dsimp at h2
      omega⟩)
