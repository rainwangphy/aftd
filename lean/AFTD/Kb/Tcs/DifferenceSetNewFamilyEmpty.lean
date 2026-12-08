import AFTD.Prelude
import AFTD.Kb.Tcs.DifferenceSetNewFamily
import AFTD.Kb.Tcs.FinsetCardGeOneAddClogOfMidpointBalanced

/-!
# difference_set_new_family_empty

Topic: combinatorics   Node: 35ddc855494a

Provenance: helper lemma. arXiv:2612.07668 Theorem 10

For any prime p, natural numbers r, t, M with M ≠ 0, family of linear forms f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p, and constants c : Fin t → ZMod p, the difference set difference_set_new_family ∅ f c on the empty index set is the empty set.
-/

open Classical in
/-- When the base index set R is empty, the constructed difference set is empty. -/
theorem difference_set_new_family_empty
    {p r t M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (c : Fin t → ZMod p) :
    difference_set_new_family (∅ : Finset (ZMod ((t - 1) * (t + 1) * M))) f c = ∅ := by first | exact finset_card_ge_one_add_clog_of_midpoint_balanced | (apply finset_card_ge_one_add_clog_of_midpoint_balanced <;> assumption) | (apply finset_card_ge_one_add_clog_of_midpoint_balanced <;> simp_all) | simpa using finset_card_ge_one_add_clog_of_midpoint_balanced | (simp only [difference_set_new_family] at *; first | exact finset_card_ge_one_add_clog_of_midpoint_balanced | (apply finset_card_ge_one_add_clog_of_midpoint_balanced <;> assumption) | (apply finset_card_ge_one_add_clog_of_midpoint_balanced <;> simp_all) | simpa using finset_card_ge_one_add_clog_of_midpoint_balanced)
