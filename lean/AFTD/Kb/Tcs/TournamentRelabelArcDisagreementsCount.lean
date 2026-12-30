import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# tournament_relabel_arc_disagreements_count

Topic: combinatorics   Node: 803962a4bffd

Provenance: original. Related work: Proposed here from the discussion of AFTD OP-4571. Related to Coregliano, arXiv:1503.04124 Conjecture 5.5, and Coregliano, Parente and Sato, Electron. J. Combin. 26(1) P1.44 (2019), Theorem 30 and Table 2.

Define a noncomputable natural number with the natural n implicit, taking explicit arguments A and B of type Digraph (Fin n) and f of type Equiv.Perm (Fin n). Use the Digraph adjacency relation Adj and classical decidability. Count all ordered pairs (i,j) in Fin n × Fin n satisfying both A.Adj i j and B.Adj (f j) (f i).
-/

open scoped Classical in
noncomputable def tournament_relabel_arc_disagreements_count {n : ℕ}
    (A B : Digraph (Fin n)) (f : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => A.Adj p.1 p.2 ∧ B.Adj (f p.2) (f p.1))).card
