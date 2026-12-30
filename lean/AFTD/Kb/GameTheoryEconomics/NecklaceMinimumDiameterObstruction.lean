import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# necklace_minimum_diameter_obstruction

Topic: fair_division   Node: 4f47b760166c

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.1. Obstruction to simultaneous minimization of diameter or squared loads as a selector of a common EF1 level.

On the one-color word of values 0,0,2,6,3,3 call an assignment to three recipients legal if each has two beads and there are at most four cuts. One legal assignment has load diameter at most four and sum of squared loads 76. A legal EF1 assignment exists. Every legal assignment misses level 5/3 (the level must be at most each load and at least that load after deleting some bead in the bundle), has sum of squared loads at least 76 and diameter greater than three. If EF1, its sum of squared loads is 82 and its diameter is five.
-/

namespace NecklaceRange
open Finset
abbrev Word := Fin 6 → Fin 3
def value : Fin 6 → ℕ := ![0,0,2,6,3,3]
def legal (s : Word) : Prop :=
  open_necklace_cuts s ≤ 4 ∧ ∀ i, (bundle_of s i).card = 2
def total (s : Word) (i : Fin 3) : ℕ := ∑ b ∈ bundle_of s i, value b
def ss (s : Word) : ℕ := ∑ i, total s i ^ 2
def narrow (s : Word) (r : ℕ) := ∀ i j, total s i ≤ total s j + r
def level (s : Word) (p : ℕ) : Prop :=
  ∀ i, p ≤ 3 * total s i ∧ ∃ b ∈ bundle_of s i, 3 * (total s i - value b) ≤ p
def envy (s : Word) : Prop :=
  ∀ i j, ∃ b ∈ bundle_of s j, total s j - value b ≤ total s i
instance (s : Word) : Decidable (legal s) := by unfold legal; infer_instance
instance (s : Word) (r : ℕ) : Decidable (narrow s r) := by unfold narrow; infer_instance
instance (s : Word) (p : ℕ) : Decidable (level s p) := by unfold level; infer_instance
instance (s : Word) : Decidable (envy s) := by unfold envy; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma census : ∀ a b c d e f : Fin 3, let s := ![a,b,c,d,e,f]
    legal s → ¬level s 5 ∧ 76 ≤ ss s ∧ ¬narrow s 3 ∧
      (envy s → ss s = 82 ∧ narrow s 5 ∧ ¬narrow s 4) := by
  decide +kernel
end NecklaceRange

open NecklaceRange in
theorem necklace_minimum_diameter_obstruction :
    (∃ s, legal s ∧ narrow s 4 ∧ ss s = 76) ∧
    (∃ s, legal s ∧ envy s) ∧
    ∀ s, legal s → ¬level s 5 ∧ 76 ≤ ss s ∧ ¬narrow s 3 ∧
      (envy s → ss s = 82 ∧ narrow s 5 ∧ ¬narrow s 4) := by
  refine ⟨⟨![0,1,0,1,2,2],by decide +kernel⟩,
    ⟨![0,1,2,2,0,1],by decide +kernel⟩,fun s => ?_⟩
  have e : s = ![s 0,s 1,s 2,s 3,s 4,s 5] := by funext i; fin_cases i <;> rfl
  have h := census (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
  dsimp only at h
  rwa [← e] at h
