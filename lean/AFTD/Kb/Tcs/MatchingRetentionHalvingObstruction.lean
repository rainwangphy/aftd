import AFTD.Prelude

/-!
# matching_retention_halving_obstruction

Topic: combinatorics   Node: e668dc1f647f

Provenance: helper lemma. IN-3377, OP-4566. Tests of a strengthened deletion route toward arXiv:1801.05471 Conjecture 3. Experiments 91789 and 91806.

For nonempty-edge rank-two systems on six sites, consider the number of winning masks X for which every edge A contained in X leaves a double packing after removal of X minus A, less twice the top count. The mean after one deletion can exceed half this gap. In another example deletion of the unique site of greatest influence on the top event also leaves more than half.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace Retain.Halving
open Finset
abbrev Site := Fin 6
abbrev Mask := Finset Site
abbrev Family := Finset Mask
def star : Family := {{2,3},{2,4},{0,5},{1,5},{2,5}}
def bridge : Family := {{0,1},{0,2},{1,2},{1,3,4},{3,5},{4,5}}

def wins (H : Family) (X : Mask) : Prop := ∃ A ∈ H, A ⊆ X
instance decWins (H : Family) (X : Mask) : Decidable (wins H X) := by unfold wins; infer_instance

def twice (H : Family) (X : Mask) : Prop := ∃ A ∈ H, A ⊆ X ∧ wins H (X \ A)
instance decTwice (H : Family) (X : Mask) : Decidable (twice H X) := by
  unfold twice
  infer_instance

def valid (H : Family) : Prop :=
  (∀ A ∈ H, 2 ≤ A.card ∧ ¬ twice H Aᶜ) ∧ twice H univ

instance decValid (H : Family) : Decidable (valid H) := by unfold valid; infer_instance

def tops (H : Family) (U : Mask) : ℕ := (U.powerset.filter (twice H)).card

def gap (H : Family) (U : Mask) : ℤ :=
  ((U.powerset.filter fun X => wins H X ∧
    ∀ A ∈ H, A ⊆ X → twice H (U \ (X \ A))).card : ℤ)
    - 2 * (tops H U : ℤ)

lemma star_data : valid star ∧ gap star univ = 1 ∧
    ∑ v : Site, gap star (univ.erase v) = 4 := by
  decide +kernel

lemma bridge_data : valid bridge ∧ gap bridge univ = 2 ∧
    gap bridge (univ.erase 5) = 2 ∧
    ∀ v : Site, v ≠ 5 → tops bridge (univ.erase 5) < tops bridge (univ.erase v) := by
  decide +kernel
end Retain.Halving

open Finset Retain.Halving in
/-- For nonempty-edge rank-two systems on six sites, consider the number of winning masks X for which every edge A contained in X leaves a double packing after removal of X minus A, less twice the top count. The mean after one deletion can exceed half this gap. In another example deletion of the unique site of greatest influence on the top event also leaves more than half. -/
theorem matching_retention_halving_obstruction :
    (valid star ∧ 6 * gap star univ < 2 * ∑ v : Site, gap star (univ.erase v)) ∧
    (valid bridge ∧ gap bridge univ < 2 * gap bridge (univ.erase 5) ∧
      ∀ v : Site, v ≠ 5 → tops bridge (univ.erase 5) < tops bridge (univ.erase v)) := by
  obtain ⟨a,b,c⟩ := star_data
  obtain ⟨d,e,f,g⟩ := bridge_data
  exact ⟨⟨a,by rw [b,c]; decide⟩,d,by rw [e,f]; decide,g⟩
