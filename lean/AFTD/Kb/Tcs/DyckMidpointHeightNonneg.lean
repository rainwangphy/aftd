import AFTD.Prelude

/-!
# dyck_midpoint_height_nonneg

Topic: combinatorics   Node: ff2b386cbc64

Provenance: formalization of a published result. Source: arXiv:2612.13484 Section 2

For any Dyck word w of semilength n, the midpoint height H(w) satisfies 0 ≤ H(w) ≤ n.
-/

lemma dyck_midpoint_height_nonneg_list_length (l : List DyckStep) :
    l.count DyckStep.U + l.count DyckStep.D = l.length := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp <;> omega

/-- The midpoint height of a Dyck word of semilength n is between 0 and n. -/
theorem dyck_midpoint_height_nonneg (n : ℕ) (w : DyckWord) (hw : w.semilength = n) :
    let H (l : List DyckStep) : ℤ := (2 : ℤ) * ((l.take n).count DyckStep.U : ℤ) - (n : ℤ)
    0 ≤ H w.toList ∧ H w.toList ≤ (n : ℤ) := by
  intro H
  dsimp [H]
  have hlen : w.toList.length = 2 * n := by
    rw [← hw, ← DyckWord.two_mul_semilength_eq_length]
  have htake_len : (w.toList.take n).length = n := by
    rw [List.length_take]
    omega
  have hsum := dyck_midpoint_height_nonneg_list_length (w.toList.take n)
  have hle : (w.toList.take n).count DyckStep.D ≤ (w.toList.take n).count DyckStep.U :=
    w.count_D_le_count_U n
  constructor
  · omega
  · omega
