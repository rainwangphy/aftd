import AFTD.Prelude

/-!
# ordinal_ef1_shifted_block_minimum

Topic: fair_division   Node: d2d540c749d5

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

Across k shifted interior pairs, let X be the first owners of k+1 original pairs. A new pair has old owners (not Xᵢ, Xᵢ₊₁) and new owners (Yᵢ, not Yᵢ). Among all choices of Y, the least number of changed owners is the number of consecutive changes in X. This pointwise minimum does not constrain the distribution of Y.
-/

theorem ordinal_ef1_shifted_block_minimum (k : ℕ) (X : Fin (k+1) → Bool) :
    let cost := fun Y : Fin k → Bool =>
      ∑ i : Fin k, ((if (!X i.castSucc) = Y i then 0 else 1) +
        (if X i.succ = (!Y i) then 0 else 1) : ℕ)
    IsLeast (Set.range cost) (∑ i : Fin k, if X i.castSucc = X i.succ then 0 else 1) := by
  intro cost
  constructor
  · refine ⟨fun i => !(X i.castSucc), Finset.sum_congr rfl ?_⟩
    intro i _
    simp [eq_comm]
  · rintro _ ⟨Y,rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    cases X i.castSucc <;> cases X i.succ <;> cases Y i <;> decide
