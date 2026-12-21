import AFTD.Prelude

/-!
# completeMultipartiteOddPartCount

Topic: combinatorial_games   Node: f32b4c2c8f16

Provenance: formalization of a published result. Source: arXiv:2612.25267 Theorem 3.10

The quantity q for a complete multipartite graph with parts V i is the number of parts whose cardinality is odd.
-/

/-- The number of parts of odd order in a complete multipartite graph. -/
def completeMultipartiteOddPartCount {I : Type*} [Fintype I] (V : I → Type*) [∀ i, Fintype (V i)] : ℕ := ((Finset.univ : Finset I).filter (fun i => Odd (Fintype.card (V i)))).card
