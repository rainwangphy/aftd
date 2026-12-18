import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalProduct
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_signed_terminal_product

Topic: combinatorics   Node: 979863cdfc12

Provenance: helper lemma. OP-3598. Endpoint of the normalized column in bonsai_terminal_projection_identity. Experiments 66051 and 66062.

For every vertex x with s≥n−k inclusive descendants and strict depth d such that d plus the number of descendant leaves equals the total leaf count plus e, take the terminal product of the subtree at x. Multiply by (−1)^d times X^(n−s−d) and sum over these vertices.
-/

noncomputable def bonsai_signed_terminal_product {n : ℕ} (A : Fin n → Fin n → Prop)
    (k e : ℕ) : Polynomial ℤ :=
  let L := bonsai_fringe_count A 1
  let d := fun x => (bonsai_descendants (fun y z => A z y) x).card - 1
  let s := fun x => (bonsai_descendants A x).card
  let l := fun x => ((bonsai_descendants A x).filter
    (fun y => (bonsai_descendants A y).card = 1)).card
  ∑ x ∈ Finset.univ.filter (fun x => n-k ≤ s x ∧ d x + l x = L+e),
    (-1 : Polynomial ℤ)^(d x) * Polynomial.X^(n-s x-d x) *
      bonsai_terminal_product A x Polynomial.X
