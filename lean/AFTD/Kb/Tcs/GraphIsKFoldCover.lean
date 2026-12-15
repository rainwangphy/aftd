import AFTD.Prelude

/-!
# graph_is_k_fold_cover

Topic: graphs   Node: 9f330ba4d1bc

Provenance: formalization of a published result. Source: scout/2612-18670-vanishing-domination-ratios-in-graph-covers.md:107

A map π from the vertex set of G to that of F is a k-fold covering projection if π is surjective, maps the open neighborhood of each vertex x bijectively onto the open neighborhood of π(x), and every fiber π⁻¹({y}) has cardinality k.
-/

/-- A graph covering projection with uniform fiber cardinality k. -/
def graph_is_k_fold_cover {V W : Type*} (G : SimpleGraph V) (F : SimpleGraph W) (π : V → W) (k : ℕ) : Prop := Function.Surjective π ∧ (∀ x : V, Set.BijOn π (G.neighborSet x) (F.neighborSet (π x))) ∧ ∀ y : W, (π ⁻¹' {y}).encard = k
