import AFTD.Prelude

/-!
# minimal_pi_covers

Topic: combinatorics   Node: 7e3788228780

Provenance: formalization of a published result. Source: arXiv:2612.27071

The finset of minimal $(p,i)$-covers of a hypergraph $\mathcal{F}$: sets $C \subseteq \bigcup \mathcal{F}$ of size $p+i$ intersecting every hyperedge in at least $p$ vertices, such that no proper subset intersects every hyperedge in at least $p$ vertices.
-/

/-- The finset of minimal (p,i)-covers of a hypergraph F. -/
noncomputable def minimal_pi_covers {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (p i : ℕ) : Finset (Finset V) :=
  open scoped Classical in
  (F.biUnion id).powerset.filter fun C =>
    C.card = p + i ∧
    (∀ f ∈ F, p ≤ (C ∩ f).card) ∧
    ∀ C' ⊂ C, ∃ f ∈ F, (C' ∩ f).card < p
