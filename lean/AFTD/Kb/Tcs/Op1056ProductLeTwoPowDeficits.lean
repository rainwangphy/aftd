import AFTD.Prelude

/-!
# op1056_product_le_two_pow_deficits

Topic: combinatorics   Node: df95ab1bfae9

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; elementary product bound for compressed information.

For a finite set I of indices and positive natural alphabet sizes a(i), the product of a(i) over I is at most 2 raised to the sum over I of a(i)-1.
-/

theorem op1056_product_le_two_pow_deficits {α : Type*} [DecidableEq α] (I : Finset α)
    (a : α → ℕ) (ha : ∀ i ∈ I, 1 ≤ a i) :
    (∏ i ∈ I, a i) ≤ 2^(∑ i ∈ I, (a i-1)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
    apply Nat.mul_le_mul _ (ih (fun l hl => ha l (Finset.mem_insert_of_mem hl)))
    have h := ha i (Finset.mem_insert_self _ _)
    have := (a i-1).lt_two_pow_self
    omega
