import AFTD.Prelude

/-!
# admits_unlabeled_compression_into

Topic: learning   Node: c7bde2cb4358

Provenance: original. Related work: Decoder formulation of Kevin Guan, arXiv:2612.41877, Definition 2.1. The allowed output set is a parameter. The encoder is expressed by pointwise existence.

On a type X, for a finite class C of Boolean functions on X, a natural number k and a set A of Boolean functions on X, there exists a single decoder ρ sending every finite subset of X to a member of A. For every v in C and every finite query Y in X, some subset S of Y of cardinality at most k has ρ(S) agreeing with v throughout Y. Only the coordinates in S are supplied to the decoder.
-/

/-- Unlabeled compression with allowed outputs A. Use the universe for ordinary compression and C for proper compression of a nonempty class. -/
def admits_unlabeled_compression_into {X : Type*} (C : Finset (X → Bool))
    (k : ℕ) (A : Set (X → Bool)) : Prop := ∃ ρ : Finset X → (X → Bool), (∀ S, ρ S ∈ A) ∧
    ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
      S ⊆ Y ∧ S.card ≤ k ∧ ∀ x ∈ Y, ρ S x = v x
