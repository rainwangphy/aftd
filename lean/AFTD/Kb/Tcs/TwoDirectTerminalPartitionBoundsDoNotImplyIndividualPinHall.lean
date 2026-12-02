import AFTD.Prelude

/-!
# two_direct_terminal_partition_bounds_do_not_imply_individual_pin_hall

Topic: graphs   Node: 96fcbc70a258

Provenance: helper lemma.

There is an explicit rank-three terminal incidence system with two direct edges satisfying every known three-copy partition inequality, but each pair of individual pins has a Hall obstruction for the usual conservative reservation quotas.
-/

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
def op2092_pin_leaves : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1, 2}
  | 1 => {1, 2}
  | 2 => {0, 1, 2}
def op2092_pin_direct_degree (i : Fin 3) : ℕ := if i = 1 then 2 else 1

open scoped Classical in
theorem two_direct_terminal_partition_bounds_do_not_imply_individual_pin_hall :
  (∀ S : Finset (Fin 3), 2 ≤ S.card →
    3 * (∑ i ∈ S, (op2092_pin_leaves i).card) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) <
    3 * (S.biUnion op2092_pin_leaves).card + 15 * (S.card - 1)) ∧
  (∀ f : Fin 3 → Fin 3,
    5 * ((Finset.univ.image f).card - 1) ≤
      (∑ i : Fin 3, (((op2092_pin_leaves i).image f).card - 1)) +
      (if f 0 ≠ f 1 then 3 else 0) + (if f 1 ≠ f 2 then 3 else 0)) ∧
  (∀ a b : Fin 3, a ≠ b → ∃ S : Finset (Fin 3),
    (S.biUnion op2092_pin_leaves).card <
    ∑ i ∈ S, ((op2092_pin_leaves i).card + op2092_pin_direct_degree i -
      (if i = a ∨ i = b then 2 else 5))) := by refine ⟨?_, ?_, ?_⟩ <;> decide
