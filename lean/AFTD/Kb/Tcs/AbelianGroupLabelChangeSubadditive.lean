import AFTD.Prelude

/-!
# abelian_group_label_change_subadditive

Topic: algorithms   Node: bf7d4128e8d0

Provenance: helper lemma. arXiv:2612.47002 Section 15 line 6317

For any finite abelian group G, real labeling x on G, and shifts g, h in G, the total absolute label change under the shift g + h is at most the change under g plus the change under h.
-/

/-- The shift variation of a vertex labeling is subadditive under addition of group shifts. -/
theorem abelian_group_label_change_subadditive
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G → ℝ) (g h : G) :
    (∑ v : G, |x v - x (v + (g + h))|) ≤ (∑ v : G, |x v - x (v + g)|) + (∑ v : G, |x v - x (v + h)|) := by
  have h1 : (∑ v : G, |x v - x (v + (g + h))|) ≤ ∑ v : G, (|x v - x (v + g)| + |x (v + g) - x (v + (g + h))|) := by
    apply Finset.sum_le_sum
    intro v _
    exact abs_sub_le (x v) (x (v + g)) (x (v + (g + h)))
  rw [Finset.sum_add_distrib] at h1
  have h2 : (∑ v : G, |x (v + g) - x (v + (g + h))|) = ∑ v : G, |x v - x (v + h)| := by
    have h_assoc : (fun v => |x (v + g) - x (v + (g + h))|) = fun v => |x (v + g) - x ((v + g) + h)| := by
      ext v
      rw [add_assoc]
    rw [h_assoc]
    exact Equiv.sum_comp (Equiv.addRight g) (fun w => |x w - x (w + h)|)
  rw [h2] at h1
  exact h1
