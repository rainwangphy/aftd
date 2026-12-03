import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# magic_rectangle_prod

Topic: quantum   Node: 6a65ad27caa5

Provenance: formalization of a published result. Source: arXiv:2612.01489 eq. (15)

For a finset T of Fin n and a map f : Fin n → A to a monoid A, magic_rectangle_prod T f is defined as ((T.sort (· ≤ ·)).map f).prod.
-/

/-- Ordered product of elements f j over a subset T sorted in increasing order. -/
def magic_rectangle_prod {A : Type*} [Monoid A] {n : ℕ} (T : Finset (Fin n)) (f : Fin n → A) : A := ((T.sort (· ≤ ·)).map f).prod
