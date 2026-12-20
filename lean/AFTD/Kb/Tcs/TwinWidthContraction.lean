import AFTD.Prelude
import AFTD.Kb.Tcs.TwinWidthRedNeighbors

/-!
# twin_width_contraction

Topic: algorithms   Node: fe6718b0921d

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Partition form of the supplied width-k contraction sequence. At n=0 the sequence is empty.

The n maps C i partition the vertices of G by equal labels. At stage i there are exactly n−i occupied labels. Vertices in the same part stay together at every later stage, and each label has at most k red neighbors at each stage. For positive n these are the singleton partition through the one-part partition, merging exactly two parts at each step.
-/

/-- The n maps C i partition the vertices of G by equal labels. At stage i there are exactly n−i occupied labels. Vertices in the same part stay together at every later stage, and each label has at most k red neighbors at each stage. For positive n these are the singleton partition through the one-part partition, merging exactly two parts at each step. -/
def twin_width_contraction {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Fin n → Fin n → Fin n) (k : ℕ) : Prop :=
  (∀ i : Fin n, (Finset.univ.image (C i)).card = n - i.val) ∧
  (∀ i j : Fin n, i ≤ j → ∀ x y, C i x = C i y → C j x = C j y) ∧
  ∀ i a : Fin n, (twin_width_red_neighbors G (C i) a).card ≤ k
