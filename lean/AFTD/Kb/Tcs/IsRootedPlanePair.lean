import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneMapIncidence

/-!
# is_rooted_plane_pair

Topic: graphs   Node: b92a04bb3ac5

Provenance: helper lemma. OP-4809, permutation model for arXiv:2612.48978 §1. Color the root tail white and head black. Rotation around white and black vertices gives σ and τ. Two steps around a face act by στ on edges directed from white to black. The transitivity condition gives connectedness and the Euler identity gives genus zero for the oriented surface of the rotations.

For d a multiset of natural half-degrees and n its sum, a PlaneMapLabel n consists of a root in Fin n and permutations σ and τ of Fin n. A label is_rooted_plane_pair d if the cycle lengths of στ including its fixed points form d, the number of vertices of PlaneMapVertices σ τ plus the cardinality of d is n + 2, and every predicate containing the root and preserved by σ and τ holds on every label.
-/

abbrev PlaneMapLabel (n : ℕ) := Fin n × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

noncomputable def is_rooted_plane_pair (d : Multiset ℕ) (p : PlaneMapLabel d.sum) : Prop :=
  let σ := p.2.1
  let τ := p.2.2
  (σ * τ).cycleType + Multiset.replicate (d.sum - (σ * τ).support.card) 1 = d ∧
  Nat.card (PlaneMapVertices σ τ) + d.card = d.sum + 2 ∧
  ∀ P : Fin d.sum → Prop, P p.1 → (∀ i, P i → P (σ i)) → (∀ i, P i → P (τ i)) → ∀ i, P i
