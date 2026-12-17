import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_fringe_count

Topic: combinatorics   Node: e40505121438

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

The number of vertices with exactly k inclusive descendants.
-/

noncomputable def bonsai_fringe_count {n : ℕ} (A : Fin n → Fin n → Prop) (k : ℕ) : ℕ := (Finset.univ.filter (fun x => (bonsai_descendants A x).card = k)).card
