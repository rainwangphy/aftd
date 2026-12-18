import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_terminal_product

Topic: combinatorics   Node: a19a10f421ef

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Extend the terminal path bound of bonsai_broom_prefix_cost from constructed forests to a large branch of arbitrary shape. Experiments 66035, 66051.

In the subtree rooted at a, count for each leaf y the ancestors of y in this subtree having just one leaf below them, including y. If their number is h, take a factor 1+t+…+t^(h−1). Multiply these factors over the leaves of the subtree.
-/

noncomputable def bonsai_terminal_product {n : ℕ} (A : Fin n → Fin n → Prop)
    (a : Fin n) {R : Type} [CommRing R] (t : R) : R := by
  classical
  let leaves := fun x => (bonsai_descendants A x).filter
    (fun y => (bonsai_descendants A y).card = 1)
  exact ∏ y ∈ leaves a, ∑ i ∈ Finset.range (((bonsai_descendants A a).filter
    (fun x => A x y ∧ (leaves x).card = 1)).card), t^i
