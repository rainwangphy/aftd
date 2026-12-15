import AFTD.Prelude

/-!
# erdos_matching_two_star_no_three_disjoint

Topic: combinatorics   Node: 18ca85744db5

Provenance: formalization of a published result. Source: arXiv:2612.18564 Section 1.2

For any n, r, and any vertices u, v in Fin n, the 2-star family of all r-element subsets of Fin n containing u or v contains no three pairwise disjoint sets.
-/

/-- A 2-star of r-element subsets of Fin n has no three pairwise disjoint members. -/
theorem erdos_matching_two_star_no_three_disjoint (n r : ℕ) (u v : Fin n) :
    let F := (Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter fun S => u ∈ S ∨ v ∈ S
    ¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
  intro F h
  rcases h with ⟨X, hX, Y, hY, Z, hZ, -, -, -, dXY, dXZ, dYZ⟩
  dsimp [F] at hX hY hZ
  rw [Finset.mem_filter] at hX hY hZ
  rcases hX.2 with huX | hvX
  · rcases hY.2 with huY | hvY
    · exact Finset.disjoint_left.mp dXY huX huY
    · rcases hZ.2 with huZ | hvZ
      · exact Finset.disjoint_left.mp dXZ huX huZ
      · exact Finset.disjoint_left.mp dYZ hvY hvZ
  · rcases hY.2 with huY | hvY
    · rcases hZ.2 with huZ | hvZ
      · exact Finset.disjoint_left.mp dYZ huY huZ
      · exact Finset.disjoint_left.mp dXZ hvX hvZ
    · exact Finset.disjoint_left.mp dXY hvX hvY
