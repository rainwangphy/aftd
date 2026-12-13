import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeRowSupportPolynomialBound
import AFTD.Kb.Tcs.ThreeUniformListsSupportProfile
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# three_uniform_lists_sharp_weight_bound

Topic: combinatorics   Node: cdcadbaa902d

Provenance: helper lemma. Three-row evidence for arXiv:2612.00371v1, Conjecture 8.2.

Every indexed family of three finite s-element lists, for s positive, has minimal-transversal weight at least 29/48. The separately constructed 12-uniform three-row example has exactly this weight, so the bound is sharp. Repeated lists are included.
-/

theorem three_uniform_lists_sharp_weight_bound {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0 < s) (R : Fin 3 → Finset V) (hR : ∀ i, (R i).card = s) :
    (29 : ℝ) / 48 ≤ uniform_minimal_transversal_weight s (Finset.univ.image R) := by
  obtain ⟨a, b, c, t, x, y, z, ha, hb, hc, ht, hx, hy, hz, hr1, hr2, hr3, heq⟩ :=
    three_uniform_lists_support_profile s hs R hR
  rw [heq]
  exact three_row_support_polynomial_bound a b c t x y z ha hb hc ht hx hy hz hr1 hr2 hr3
