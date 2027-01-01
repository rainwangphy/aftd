import AFTD.Prelude

/-!
# zmod3_sq_of_ne_zero

Topic: circuits   Node: 460828e8ef6c

Provenance: helper lemma. arXiv:2612.45030, Section 3.1, proof of Lemma 2

For any nonzero element $w \in \mathbb{Z}/3\mathbb{Z}$, $w^2 = 1$ in $\mathbb{Z}/3\mathbb{Z}$.
-/

/-- Every non-zero element in ZMod 3 squares to 1. -/
theorem zmod3_sq_of_ne_zero {w : ZMod 3} (hw : w ≠ 0) : w ^ 2 = 1 := by
  fin_cases w
  · contradiction
  · rfl
  · rfl
