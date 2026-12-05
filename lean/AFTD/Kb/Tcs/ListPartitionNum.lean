import AFTD.Prelude
import AFTD.Kb.Tcs.IsListKrColorable

/-!
# listPartitionNum

Topic: graphs   Node: 3ea3b00a30d1

Provenance: formalization of a published result. Source: arXiv:2612.04413 Sec. 1

The list partition number ch_r(G) of a graph G is the minimum list size q such that G is list (r, q)-colorable with no monochromatic K_r.
-/

/-- The list partition number ch_r(G) is the least list size guaranteeing a coloring with no monochromatic K_r. -/
noncomputable def listPartitionNum {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ := sInf {q : ℕ | IsListKrColorable G r q}
