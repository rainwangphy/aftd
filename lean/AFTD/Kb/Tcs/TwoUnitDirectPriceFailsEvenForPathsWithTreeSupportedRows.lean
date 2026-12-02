import AFTD.Prelude
import AFTD.Kb.Tcs.Support

/-!
# two_unit_direct_price_fails_even_for_paths_with_tree_supported_rows

Topic: graphs   Node: 01a310a993ba

Provenance: helper lemma. Original partial work toward Question 1 of arXiv:2611.26556 (OP-2092).

There is an incidence system with six centers whose four direct edges are a union of paths, whose ordinary supports span subtrees of a single tree and have size at most three, and whose repeated incidence count plus twice the direct edge count is strictly below five times one less than the number of centers on every nonsingleton subset. Every valid coloring of the centers is constant.
-/

namespace PathForest2092
open Finset
def direct : Fin 6 → Finset (Fin 6)
  | 0 => {3}
  | 1 => {5}
  | 2 => {3,4}
  | 3 => {0,2}
  | 4 => {2}
  | 5 => {1}
def tree : Fin 6 → Finset (Fin 6)
  | 0 => {1,5}
  | 1 => {0,2,4}
  | 2 => {1,3}
  | 3 => {2}
  | 4 => {1}
  | 5 => {0}
def support : Fin 4 → Finset (Fin 6)
  | 0 => {0,1,2}
  | 1 => {2,3}
  | 2 => {1,4}
  | 3 => {0,5}
def count : Fin 4 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 4
  | 3 => 4
def repeated (S : Finset (Fin 6)) := ∑ i : Fin 4,count i*(((support i)∩S).card-1)
def internal (g : Fin 6 → Finset (Fin 6)) (S : Finset (Fin 6)) := (∑ i∈S,((g i) ∩ S).card)/2
def disagreements (S : Finset (Fin 6)) (a : Fin 4) (b : Fin 3) (c d : Fin 5) (i : Fin 6) :=
  let reds : Fin 4 → ℕ := ![a.val,b.val,c.val,d.val]
  ((direct i).filter (fun j => ¬(j∈S ↔ i∈S))).card+
    ∑ t : Fin 4,if i∈support t then (if i∈S then count t-reds t else reds t) else 0

def data :=
  (∀ t,internal tree (support t)+1=(support t).card) ∧
  (∀ i : Fin 6,(direct i).card≤2) ∧
  (∀ S : Finset (Fin 6), 2≤S.card → repeated S+2*internal direct S < 5*(S.card-1)) ∧
  (repeated Finset.univ=16 ∧ internal direct Finset.univ=4) ∧
  (∀ S : Finset (Fin 6),∀ a b c d,(∀ i,disagreements S a b c d i ≤ 2) → S=∅ ∨ S=Finset.univ)
end PathForest2092

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
open PathForest2092 in
theorem two_unit_direct_price_fails_even_for_paths_with_tree_supported_rows : data := by
  unfold PathForest2092.data
  exact ⟨by decide,by decide,by decide,⟨by decide,by decide⟩,by decide⟩
