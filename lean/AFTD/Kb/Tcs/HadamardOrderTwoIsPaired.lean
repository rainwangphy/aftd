import AFTD.Prelude
import AFTD.Kb.Tcs.HasHadamardPairing
import AFTD.Kb.Tcs.IsHadamardMatrix

/-!
# hadamard_order_two_is_paired

Topic: combinatorics   Node: 67e4f5415f0e

Provenance: formalization of a published result. Source: arXiv:2612.25699 Sec. 7

Every real Hadamard matrix H of order 2 (satisfying IsHadamardMatrix H) has a Hadamard pairing into 2x2 blocks.
-/

def hadamard_order_two_is_paired_equiv : Fin 1 × Fin 2 ≃ Fin 2 where
  toFun := fun (_, a) => a
  invFun := fun a => (0, a)
  left_inv := fun ⟨_, _⟩ => Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := fun _ => rfl

/-- Every real Hadamard matrix of order 2 has a Hadamard pairing. -/
theorem hadamard_order_two_is_paired (H : Matrix (Fin 2) (Fin 2) ℤ) (hH : IsHadamardMatrix H) : HasHadamardPairing 1 H := by
  use hadamard_order_two_is_paired_equiv, hadamard_order_two_is_paired_equiv
  intro i j
  exact hH
