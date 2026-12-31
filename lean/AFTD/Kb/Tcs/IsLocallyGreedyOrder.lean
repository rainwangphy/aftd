import AFTD.Prelude
import AFTD.Kb.Tcs.LgaStep

/-!
# is_locally_greedy_order

Topic: approximation   Node: 2a7d9e328260

Provenance: formalization of a published result. Source: scout/2612-46250-a-uniform-3-approximation-for-locally-greedy-superstrings.md:316

An order A of S is locally greedy if it is the result of a sequence of LGA merge steps starting from the collection of singleton blocks {[u] | u in S}.
-/

/-- An order A is locally greedy for S if it is produced by LGA from the singleton blocks. -/
def is_locally_greedy_order {α : Type*} [DecidableEq α] (S : Finset (List α)) (A : List (List α)) : Prop :=
  Relation.ReflTransGen lga_step (S.image (fun u => [u])) {A}
