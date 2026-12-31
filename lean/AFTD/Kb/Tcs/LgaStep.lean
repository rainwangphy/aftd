import AFTD.Prelude
import AFTD.Kb.Tcs.StringOverlapLen

/-!
# lga_step

Topic: approximation   Node: 94dcdad2b39e

Provenance: formalization of a published result. Source: scout/2612-46250-a-uniform-3-approximation-for-locally-greedy-superstrings.md:307

A transition of the Locally Greedy Algorithm: two distinct blocks B1 and B2 of current strings are merged into B1 ++ B2 if changing either B1 or B2 cannot increase the overlap between the last string of B1 and the first string of B2.
-/

/-- A single merge step of the Locally Greedy Algorithm. -/
def lga_step {α : Type*} [DecidableEq α] (blocks blocks' : Finset (List (List α))) : Prop :=
  ∃ B₁ ∈ blocks, ∃ B₂ ∈ blocks, B₁ ≠ B₂ ∧
    (∀ B ∈ blocks, B ≠ B₁ →
      string_overlap_len (B₁.getLastD []) (B.headD []) ≤
      string_overlap_len (B₁.getLastD []) (B₂.headD [])) ∧
    (∀ B ∈ blocks, B ≠ B₂ →
      string_overlap_len (B.getLastD []) (B₂.headD []) ≤
      string_overlap_len (B₁.getLastD []) (B₂.headD [])) ∧
    blocks' = (blocks.erase B₁).erase B₂ ∪ {B₁ ++ B₂}
