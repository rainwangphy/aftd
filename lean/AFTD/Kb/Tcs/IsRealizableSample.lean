import AFTD.Prelude

/-!
# is_realizable_sample

Topic: learning   Node: 7b21174a436a

Provenance: formalization of a published result. Source: arXiv:2612.23478, Section 1.1: a sample is a subset of the full sample of some concept of the class.

For a class H of functions X → Bool and a finite set S of pairs in X × Bool, is_realizable_sample H S says that some h in H satisfies h e.1 = e.2 for every e in S.
-/

def is_realizable_sample {X : Type*} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ h ∈ H, ∀ e ∈ S, h e.1 = e.2
