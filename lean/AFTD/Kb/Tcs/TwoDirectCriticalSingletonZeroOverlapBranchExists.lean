import AFTD.Prelude

/-!
# two_direct_critical_singleton_zero_overlap_branch_exists

Topic: graphs   Node: 10ada8afceef

Provenance: helper lemma.

An explicit rank-three tight terminal system has critical subsets meeting in one center, both direct edges have zero shared leaves, and an explicit nontrivial cut is valid.
-/

open Finset
open scoped Classical

def op2092ZeroRows : Fin 5 → Finset (Fin 11)
  | 0 => {0,1,2,3,7}
  | 1 => {8,9,10}
  | 2 => {4,5,6,7}
  | 3 => {0,1,2,3,8,9,10}
  | 4 => {4,5,6,7,8,9,10}
def op2092ZeroErrors (i : Fin 5) : ℕ :=
  ((op2092ZeroRows i).filter (fun l => ¬(l ∈ ({0,1,2,3,8} : Finset (Fin 11)) ↔ (i = 0 ∨ i = 3)))).card

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem two_direct_critical_singleton_zero_overlap_branch_exists :
(∀ l : Fin 11, ((Finset.univ : Finset (Fin 5)).filter (fun i => l ∈ op2092ZeroRows i)).card ≤ 3) ∧
  (∀ S : Finset (Fin 5), 2 ≤ S.card →
    3 * (∑ i ∈ S, (op2092ZeroRows i).card) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) <
    3 * (S.biUnion op2092ZeroRows).card + 15 * (S.card-1)) ∧
  ((∑ i : Fin 5, (op2092ZeroRows i).card) + 5 =
    (Finset.univ.biUnion op2092ZeroRows).card + 5 * (5-1)) ∧
  ((∑ i ∈ ({0,1,3} : Finset (Fin 5)), (op2092ZeroRows i).card) + 3 =
    (({0,1,3} : Finset (Fin 5)).biUnion op2092ZeroRows).card + 5 * (3-1)) ∧
  ((∑ i ∈ ({1,2,4} : Finset (Fin 5)), (op2092ZeroRows i).card) + 3 =
    (({1,2,4} : Finset (Fin 5)).biUnion op2092ZeroRows).card + 5 * (3-1)) ∧
  (({0,1,3} : Finset (Fin 5)) ∩ {1,2,4} = {1}) ∧
  ((op2092ZeroRows 0 ∩ op2092ZeroRows 1).card = 0) ∧
  ((op2092ZeroRows 1 ∩ op2092ZeroRows 2).card = 0) ∧
  (∀ i : Fin 5, op2092ZeroErrors i + (if i=0 ∨ i=1 then 1 else 0) ≤ 2) := by
  decide
