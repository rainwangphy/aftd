import AFTD.Prelude

/-!
# two_direct_three_copy_partition_bounds_do_not_force_sharp_density

Topic: graphs   Node: e5b9d6d4783c

Provenance: helper lemma.

An explicit system with four centers, five cubic leaves and two direct edges has center degrees at least four and satisfies the three-copy inequality for every center partition, yet its edge count misses the sharp density bound. This is an obstruction to using those inequalities alone, not a 2-immune graph.
-/

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
def op2092_partition_leaves : Fin 5 → Finset (Fin 4)
  | 0 => {0, 1, 3}
  | 1 => {0, 1, 3}
  | 2 => {0, 2, 3}
  | 3 => {0, 2, 3}
  | 4 => {1, 2, 3}

open scoped Classical in
theorem two_direct_three_copy_partition_bounds_do_not_force_sharp_density :
  (∀ i : Fin 5, (op2092_partition_leaves i).card = 3) ∧
  (∀ v : Fin 4,
    4 ≤ ((Finset.univ : Finset (Fin 5)).filter (fun i => v ∈ op2092_partition_leaves i)).card +
      (if v = 1 then 2 else if v = 0 ∨ v = 2 then 1 else 0)) ∧
  (∀ f : Fin 4 → Fin 4,
    5 * ((Finset.univ.image f).card - 1) ≤
      (∑ i : Fin 5, (((op2092_partition_leaves i).image f).card - 1)) +
      (if f 0 ≠ f 1 then 3 else 0) + (if f 1 ≠ f 2 then 3 else 0)) ∧
  7 * (3 * 5 + 2) < 15 * (4 + 5 - 1) := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
