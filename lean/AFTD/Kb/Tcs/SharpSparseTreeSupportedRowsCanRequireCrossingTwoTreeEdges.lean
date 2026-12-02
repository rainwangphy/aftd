import AFTD.Prelude

/-!
# sharp_sparse_tree_supported_rows_can_require_crossing_two_tree_edges

Topic: graphs   Node: 4ae0d6812537

Provenance: helper lemma. Original partial work toward Question 1 of arXiv:2611.26556 (OP-2092).

On four centers, some rows of rank at most three supported on a tree and direct edges of maximum degree two satisfy strict sharp sparsity on every subset. A valid nonconstant coloring exists, but every feasible coloring crosses at least two edges of the support tree.
-/

namespace TreeMiss2092
open Finset
def tree : Fin 4 → Finset (Fin 4)
  | 0 => {1,2}
  | 1 => {0,3}
  | 2 => {0}
  | 3 => {1}
def direct : Fin 4 → Finset (Fin 4)
  | 0 => {3}
  | 1 => {2}
  | 2 => {1,3}
  | 3 => {0,2}
def supports (l : Fin 5) : Finset (Fin 4) := if l<3 then {0,2} else {0,1,3}
def rows (i : Fin 4) := Finset.univ.filter (fun l : Fin 5 => i∈supports l)
def within (D : Fin 4 → Finset (Fin 4)) (S : Finset (Fin 4)) := (∑ i∈S,((D i)∩S).card)/2
def boundary (S : Finset (Fin 4)) := ∑ i∈S,((tree i) \ S).card
def fits (S : Finset (Fin 4)) (T : Finset (Fin 5)) := ∀ i : Fin 4,
  ((rows i).filter (fun l => ¬(l∈T ↔ i∈S))).card+((direct i).filter (fun j => ¬(j∈S ↔ i∈S))).card≤2
def data :=
  (∀ l : Fin 5, within tree (supports l)+1=(supports l).card) ∧
  (∀ i : Fin 4,(direct i).card≤2) ∧
  (∀ S : Finset (Fin 4), 2≤S.card → 3*(∑i∈S,(rows i).card)+7*within direct S <
      3*(S.biUnion rows).card+15*(S.card-1)) ∧
  (∀ S : Finset (Fin 4), boundary S=1 → ∀ T : Finset (Fin 5), ¬fits S T) ∧
  (∃ T : Finset (Fin 5), fits {0,3} T)
end TreeMiss2092

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
open TreeMiss2092 in
theorem sharp_sparse_tree_supported_rows_can_require_crossing_two_tree_edges : data := by
  unfold TreeMiss2092.data TreeMiss2092.fits
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩
