import AFTD.Prelude

/-!
# bonsai_broom_factor

Topic: combinatorics   Node: 6ac8ebc12066

Provenance: helper lemma. OP-3598, auxiliary normalized antichain polynomial for the two-vertex side ambiguity. Experiments 65695, 65697, 65702.

For elements t and w of a commutative ring, and natural i and j, the factor is 1 + (t−w) times w^j times the sum of t^h for 0 ≤ h < i. For w=t/(1+ty) it is the cut polynomial divided by (1+ty)^(j+1) for a chain of i internal vertices ending in j+1 leaves. At i=0 the corresponding forest consists of j+1 leaves.
-/

def bonsai_broom_factor {R : Type} [CommRing R] (t w : R) (i j : ℕ) : R := 1 + (t-w) * w^j * ∑ h ∈ Finset.range i, t^h
