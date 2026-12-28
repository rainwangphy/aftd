import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.DigraphInduce

/-!
# digraph_induced_copy_count

Topic: combinatorics   Node: 6c9ec984334d

Provenance: formalization of a published result. Source: Burke, Lidický, Pfender and Phillips, arXiv:2103.07047, Section 1, I(H,T) for tournaments, extended to finite digraphs.

For digraphs H on a finite type U and T on a finite type V with decidable equality on V, count the vertex subsets X of V of size |U| such that the induced digraph T[X] contains an induced copy of H. Each such X is counted once, irrespective of the number of embeddings.
-/

open scoped Classical in
noncomputable def digraph_induced_copy_count {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (H : Digraph U) (T : Digraph V) : ℕ :=
  ((Finset.univ.powersetCard (Fintype.card U)).filter
    (fun X => digraph_has_induced_copy H (digraph_induce T X))).card
