import AFTD.Prelude

/-!
# two_direct_tight_unbalanced_coloring_resists_one_or_two_flips

Topic: graphs   Node: cba427a8b627

Provenance: helper lemma.

An explicit tight terminal two-edge system has a feasible unbalanced two-copy coloring for which every change of one or two individual center or leaf colors breaks feasibility or makes the center coloring constant.
-/

open Finset
open scoped Classical

def op2092RecolorTwoRows : Fin 3 → Finset (Fin 7)
  | 0 => {0,1,2,3,4}
  | 1 => {1,2,3,4,5,6}
  | 2 => {0,1,2,5,6}

def op2092RecolorOriginalRows : Fin 3 → Finset (Fin 3)
  | 0 => {0,1,2}
  | 1 => {1,2}
  | 2 => {0,1,2}

def op2092RecolorTwoCenters : Fin 3 → Bool := ![false,true,false]
def op2092RecolorTwoLeaves : Fin 7 → Bool := ![false,false,false,true,true,true,true]

def op2092RecolorTwoValid (r : Fin 3 → Bool) (b : Fin 7 → Bool) : Prop :=
  (∃ i j, r i ≠ r j) ∧
  ∀ i, ((op2092RecolorTwoRows i).filter (fun l => r i ≠ b l)).card ≤ 2

instance (r : Fin 3 → Bool) (b : Fin 7 → Bool) : Decidable (op2092RecolorTwoValid r b) := by
  unfold op2092RecolorTwoValid
  infer_instance

def op2092FlipCenter (s : Fin 10) (r : Fin 3 → Bool) (i : Fin 3) : Bool :=
  if s.val = i.val then !(r i) else r i

def op2092FlipLeaf (s : Fin 10) (b : Fin 7 → Bool) (i : Fin 7) : Bool :=
  if s.val = i.val + 3 then !(b i) else b i

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem two_direct_tight_unbalanced_coloring_resists_one_or_two_flips :
  (∀ S : Finset (Fin 3), 2 ≤ S.card →
    3 * (∑ i ∈ S, (op2092RecolorOriginalRows i).card) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) <
    3 * (S.biUnion op2092RecolorOriginalRows).card + 15 * (S.card - 1)) ∧
  (3 * (∑ i : Fin 3, (op2092RecolorOriginalRows i).card) + 14 + 1 =
    3 * ((Finset.univ : Finset (Fin 3)).biUnion op2092RecolorOriginalRows).card + 15 * (3 - 1)) ∧
  op2092RecolorTwoValid op2092RecolorTwoCenters op2092RecolorTwoLeaves ∧
  op2092RecolorTwoCenters 0 ≠ op2092RecolorTwoCenters 1 ∧
  op2092RecolorTwoCenters 1 ≠ op2092RecolorTwoCenters 2 ∧
  op2092RecolorTwoLeaves 3 = op2092RecolorTwoLeaves 4 ∧
  op2092RecolorTwoLeaves 5 = op2092RecolorTwoLeaves 6 ∧
  (∀ s : Fin 10, ¬ op2092RecolorTwoValid
    (op2092FlipCenter s op2092RecolorTwoCenters) (op2092FlipLeaf s op2092RecolorTwoLeaves)) ∧
  (∀ s t : Fin 10, s ≠ t → ¬ op2092RecolorTwoValid
    (op2092FlipCenter t (op2092FlipCenter s op2092RecolorTwoCenters))
    (op2092FlipLeaf t (op2092FlipLeaf s op2092RecolorTwoLeaves))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
