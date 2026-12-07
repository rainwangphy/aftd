import AFTD.Prelude

/-!
# op1056_below_plotkin_pair_property

Topic: combinatorics   Node: 2e4a12e86fc4

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

The replacement-pair property for finite nontrivial mixed Hamming products restricted to radii r for which r+1 is strictly less than the sum of 1−1/(a i). If there are maximal radius-r codes of different sizes, two possibly different maximal radius-r codes of different sizes have colorable distance-(r+1) graphs with one plus the product graph degree colors.
-/

def op1056_below_plotkin_pair_property : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ) (r : ℕ), (∀ i,2≤a i) →
    (r:ℝ)+1 < ∑ i,(1-(a i:ℝ)⁻¹) →
    let maximal := fun C : Finset (∀ i,Fin (a i)) =>
      (∀ x∈C,∀ y∈C,x≠y → r<hammingDist x y) ∧ (∀ x,∃ y∈C,hammingDist x y≤r)
    let colorable := fun C : Finset (∀ i,Fin (a i)) =>
      ∃ f : (∀ i,Fin (a i)) → Fin (1+∑ i,(a i-1)),
        ∀ x∈C,∀ y∈C,hammingDist x y=r+1 → f x≠f y
    (∃ C D,maximal C ∧ maximal D ∧ C.card≠D.card) →
      ∃ C D,maximal C ∧ maximal D ∧ C.card≠D.card ∧ colorable C ∧ colorable D
