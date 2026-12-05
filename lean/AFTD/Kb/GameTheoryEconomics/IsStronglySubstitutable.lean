import AFTD.Prelude

/-!
# IsStronglySubstitutable

Topic: matching_markets   Node: e13fcd1e5340

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

A strict preference relation P : Finset W → Finset W → Prop and choice function C : Finset W → Finset W on finite subsets of W are strongly substitutable if for every worker w : W and all finite subsets S, S' of W satisfying S = C S, S' = C S', and P S' S, if w ∈ C (insert w S') then w ∈ C (insert w S).
-/

/-- Strong substitutability of a firm's preferences and choice function. -/
def IsStronglySubstitutable {W : Type*} [DecidableEq W]
    (P : Finset W → Finset W → Prop) (C : Finset W → Finset W) : Prop :=
  ∀ (w : W) (S S' : Finset W), S = C S → S' = C S' → P S' S → w ∈ C (insert w S') → w ∈ C (insert w S)
