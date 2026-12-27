import AFTD.Prelude

/-!
# op3412_branch_scan

Topic: combinatorics   Node: 278eb0962f42

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

For given Boolean arcs, colouring, length k, candidate list and starting colour, recursively enumerate alternating forward paths by shrinking the candidates to common out-neighbours. Return the list of total branch ranks on the k-vertex paths and the number of paths on k+1 vertices. Children are ranked from zero by decreasing number of k-vertex paths they complete, ties in list order.
-/

def op3412_branch_scan {n : ℕ} (e : Fin n → Fin n → Bool) (c : Fin n → Bool) :
    ℕ → List (Fin n) → Bool → List ℕ × ℕ | 0, s, b => ([0], (s.filter (fun x => c x == b)).length) | k + 1, s, b => let kids := (s.filter (fun x => c x == b)).map (fun x => op3412_branch_scan e c k (s.filter (e x)) (!b)); let rows := (kids.map Prod.fst).insertionSort (fun x y : List ℕ => y.length ≤ x.length); (rows.zipIdx.flatMap (fun p => p.1.map (fun r => p.2 + r)), (kids.map Prod.snd).sum)
