import AFTD.Prelude
import AFTD.Kb.Tcs.ZeroCyclicInsertionNumber
import AFTD.Kb.Tcs.InsertZeros

/-!
# zero_cyclic_insertion_number_self

Topic: combinatorics   Node: 432fbf0df424

Provenance: helper lemma. arXiv:2612.05172 Definition 3.1

For any binary word u of length n, the zero-cyclic insertion number K_0(u, u) equals 0.
-/

/-- The zero-cyclic insertion number of any binary word with itself is zero. -/
theorem zero_cyclic_insertion_number_self (n : ℕ) (u : Fin n → Bool) :
    zero_cyclic_insertion_number n u u = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, List.IsRotated.refl _, Finset.sum_const_zero⟩)
