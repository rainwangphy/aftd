import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermPrefixSelf
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.Optimization.SubmodularPermPrefixZero
import AFTD.Kb.Optimization.SubmodularPrefixMarginal

/-!
# submodular_prefix_marginal_telescoping_identity

Topic: submodular   Node: aa6ff22293be

Provenance: formalization of a published result. Source: arXiv:2612.43047 Section 3.3, equation (6)

For any function f : Finset (Fin n) → ℝ and permutation π : Equiv.Perm (Fin n), f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 = f Finset.univ + ∑ i : Fin n, max (-submodular_prefix_marginal f π i) 0.
-/

/-- Telescoping identity relating positive and negative prefix marginal parts. -/
theorem submodular_prefix_marginal_telescoping_identity {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 =
      f Finset.univ + ∑ i : Fin n, max (-submodular_prefix_marginal f π i) 0 := by
  have h_split (i : Fin n) :
      max (submodular_prefix_marginal f π i) 0 =
        submodular_prefix_marginal f π i + max (-submodular_prefix_marginal f π i) 0 := by
    linarith [max_zero_sub_max_neg_zero_eq_self (submodular_prefix_marginal f π i)]
  have h_sum :
      (∑ i : Fin n, max (submodular_prefix_marginal f π i) 0) =
        (∑ i : Fin n, submodular_prefix_marginal f π i) +
          ∑ i : Fin n, max (-submodular_prefix_marginal f π i) 0 := by
    simp_rw [h_split]
    exact Finset.sum_add_distrib
  have h_tele :
      (∑ i : Fin n, submodular_prefix_marginal f π i) = f Finset.univ - f ∅ := by
    let g : ℕ → ℝ := fun t => f (submodular_perm_prefix π t)
    have hg : ∀ i : Fin n, submodular_prefix_marginal f π i = g (i.val + 1) - g i.val := fun _ => rfl
    simp_rw [hg]
    rw [← Finset.sum_range (fun i => g (i + 1) - g i)]
    rw [Finset.sum_range_sub g n]
    have h0 : g 0 = f ∅ := by dsimp [g]; rw [submodular_perm_prefix_zero]
    have hn : g n = f Finset.univ := by dsimp [g]; rw [submodular_perm_prefix_self]
    rw [h0, hn]
  linarith [h_sum, h_tele]
