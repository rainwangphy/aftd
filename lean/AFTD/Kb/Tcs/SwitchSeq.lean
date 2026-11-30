import AFTD.Prelude
import AFTD.Kb.Tcs.ListSwitches

/-!
# switch_seq

Topic: learning   Node: 3cd3ccf9dd1f

Provenance: formalization of a published result. Source: arXiv:2611.28727 Fig. 9

For natural numbers n and k, switch_seq n k is the finite set of functions from Fin n to Bool having at most k switches in their sequence of values.
-/

/-- The concept class C_{n,k} of binary sequences on Fin n with at most k switches. -/
def switch_seq (n k : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter (fun h => list_switches (List.ofFn h) ≤ k)
