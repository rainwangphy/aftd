import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaPairwiseCosts
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo

/-!
# ef1_po_mixed_manna_single_exception

Topic: fair_division   Node: 9cd7aff24cbd

Provenance: helper lemma. OP-13, arXiv:1807.10684. The nonnegative allocation case is Theorem 4 of The Surprising Frontier of Fairness and Efficiency for Mixed Manna. The deficit minimization and pairwise cost arguments address instances with no such allocation.

A complete EF1 and Pareto-optimal allocation exists for signed additive utilities when, apart from one arbitrary item, every universally strictly negative item g costs each i a common item cost c(g) times a positive agent factor d(i). In particular the exceptional cost vector is unrestricted, all the other universal chores can have different magnitudes, and items with some nonnegative entry are unrestricted.
-/

theorem ef1_po_mixed_manna_single_exception (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (c : Fin m → ℝ) (o : Fin m)
    (hun : ∀ g, g ≠ o → (∀ i, v i g < 0) → ∀ i, v i g = -d i * c g) :
    ∃ a : Fin m → Fin n, ef1_po_mixed_manna_is_ef1 v a ∧ ef1_po_mixed_manna_is_po v a := by
  apply ef1_po_mixed_manna_pairwise_costs n m hn v (fun i => (d i)⁻¹)
    (fun i => inv_pos.mpr (hd i))
  intro i j x y hx hy h1 h2
  have eq (g : Fin m) (hg : ∀ k, v k g < 0) (hij : (d j)⁻¹ * v j g < (d i)⁻¹ * v i g) :
      g = o := by
    by_contra e
    rw [hun g e hg j,hun g e hg i,← mul_assoc,← mul_assoc,mul_neg,mul_neg,
      inv_mul_cancel₀ (hd j).ne',inv_mul_cancel₀ (hd i).ne'] at hij
    exact lt_irrefl _ hij
  exact (eq x hx h1).trans (eq y hy h2).symm
