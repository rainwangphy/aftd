import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# eval_prod_involutions

Topic: combinatorics   Node: 44434b60644d

Provenance: formalization of a published result. Source: arXiv:2612.45590 Definition 1.3, Eq (1.2)

For a natural number d, a lattice L, a family of order isomorphisms s : Fin d → L ≃o L, and a finset I : Finset (Fin d), eval_prod_involutions s I is the order isomorphism L ≃o L obtained by sorting I in increasing order with respect to ≤ on Fin d and computing the right-folded product of s i with initial value 1.
-/

/-- The composite order isomorphism over a finset of indices via right fold on sorted list. -/
def eval_prod_involutions {d : ℕ} {L : Type*} [Lattice L] (s : Fin d → L ≃o L)
    (I : Finset (Fin d)) : L ≃o L :=
  (I.sort (· ≤ ·)).foldr (fun i acc => s i * acc) 1
