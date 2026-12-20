import AFTD.Prelude
import AFTD.Kb.Tcs.HasHadamardPairing
import AFTD.Kb.Tcs.IsHadamardMatrixOrderTwo
import AFTD.Kb.Tcs.IsHadamardMatrix

/-!
# has_hadamard_pairing_order_two

Topic: combinatorics   Node: cfaaabb56164

Provenance: helper lemma. arXiv:2612.25699 Sec. 7

The standard 2x2 Hadamard matrix [[1, 1], [1, -1]] has a Hadamard pairing into 2x2 blocks.
-/

/-- The canonical 2x2 Hadamard matrix has a Hadamard pairing. -/
theorem has_hadamard_pairing_order_two : HasHadamardPairing 1 !![(1 : ℤ), 1; 1, -1] := by
  let e : Fin 1 × Fin 2 ≃ Fin (2 * 1) :=
    { toFun := Prod.snd
      invFun := fun b => (0, b)
      left_inv := fun ⟨i, _⟩ => Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun _ => rfl }
  exact ⟨e, e, fun i j => by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    exact is_hadamard_matrix_order_two⟩
