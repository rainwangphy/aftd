import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsLoopless
import AFTD.Kb.Tcs.DigraphIsMediated
import AFTD.Kb.Tcs.DigraphMaxInDegree

/-!
# mediation_number

Topic: combinatorics   Node: ee0d264fcdeb

Provenance: formalization of a published result. Source: arXiv:2612.28217, Definition 2.1

For any natural number n, the mediation number μ(n) is the infimum of the set of natural numbers k such that there exists a directed graph D : Digraph (Fin n) that is loopless, mediated, and has maximum in-degree equal to k.
-/

/-- The mediation number μ(n) of n vertices. -/
noncomputable def mediation_number (n : ℕ) : ℕ := open Classical in sInf { k : ℕ | ∃ D : Digraph (Fin n), digraph_is_loopless D ∧ digraph_is_mediated D ∧ digraph_max_in_degree D = k }
