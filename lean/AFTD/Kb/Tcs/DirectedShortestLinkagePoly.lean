import AFTD.Prelude
import AFTD.Kb.Tcs.IsShortestLinkage
import AFTD.Kb.Tcs.LinkageMonomial

/-!
# directed_shortest_linkage_poly

Topic: algorithms   Node: 4b3ae836fca5

Provenance: original. Related work: arXiv:2611.02154, Section 3

The formal enumerating polynomial in MvPolynomial (V × V) (ZMod 2) over a finite vertex type V with decidable equality, defined as the sum over all tuples P in Finset.univ for P : Fin k → { l : List V // l.Nodup } satisfying is_shortest_linkage adj pairs (fun i => (P i).val) of linkage_monomial (fun i => (P i).val).
-/

open scoped Classical in
/-- The formal enumerating polynomial over F_2 of pairwise vertex-disjoint shortest path tuples. -/
noncomputable def directed_shortest_linkage_poly {V : Type*} [DecidableEq V] [Fintype V]
    (adj : V → V → Prop) {k : ℕ} (pairs : Fin k → V × V) : MvPolynomial (V × V) (ZMod 2) :=
  ∑ P ∈ Finset.univ.filter (fun P : Fin k → { l : List V // l.Nodup } =>
    is_shortest_linkage adj pairs (fun i => (P i).val)),
    linkage_monomial (fun i => (P i).val)
