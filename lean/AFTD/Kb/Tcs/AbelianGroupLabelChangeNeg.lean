import AFTD.Prelude

/-!
# abelian_group_label_change_neg

Topic: algorithms   Node: 96759a71afcf

Provenance: helper lemma. arXiv:2612.47002 Section 15, line 6317

For any finite abelian group G with decidable equality, real labeling x on G, and element g in G, the sum over all v in G of |x v - x (v + (-g))| equals the sum over all v in G of |x v - x (v + g)|.
-/

/-- Total absolute label change under shift by -g equals the change under g. -/
theorem abelian_group_label_change_neg
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G → ℝ) (g : G) :
    (∑ v : G, |x v - x (v + (-g))|) = ∑ v : G, |x v - x (v + g)| := by
  rw [← Equiv.sum_comp (Equiv.addRight g)]
  simp only [Equiv.coe_addRight]
  apply Finset.sum_congr rfl
  intro v _
  rw [add_assoc, add_neg_cancel, add_zero, abs_sub_comm]
