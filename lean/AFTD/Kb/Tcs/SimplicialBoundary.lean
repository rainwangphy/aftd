import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# simplicial_boundary

Topic: combinatorics   Node: 2d47be82ea0c

Provenance: formalization of a published result. Source: Hatcher, Algebraic Topology (2002), Section 2.1, p. 105; Munkres, Elements of Algebraic Topology (1984), Section 5

For a finite linearly ordered type V and a ring K, the simplicial boundary of a chain c : Finset V → K evaluated at a face τ is the sum over all vertices v not in τ of (-1) raised to the number of vertices in τ less than v, times c(τ ∪ {v}).
-/

open scoped Classical in
/-- Simplicial boundary of a cochain or chain on a finite linearly ordered vertex set. -/
def simplicial_boundary {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {K : Type*} [Ring K]
    (c : Finset V → K) (τ : Finset V) : K := Finset.univ.sum (fun v => if v ∉ τ then (-1 : K) ^ (τ.filter (· < v)).card * c (insert v τ) else 0)
