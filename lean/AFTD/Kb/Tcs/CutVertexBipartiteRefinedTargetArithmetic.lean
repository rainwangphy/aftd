import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexK23RefinedTargetArithmetic
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cut_vertex_bipartite_refined_target_arithmetic

Topic: graphs   Node: 20a53d8ee286

Provenance: helper lemma. Arithmetic kernel for the terminal-block and complete-bipartite reduction toward arXiv:2612.00029, Conjecture 1.

Under the same assumptions, if C≥3(1+t), then (h−2g+1)C+1−g−s is positive.
-/

theorem cut_vertex_bipartite_refined_target_arithmetic
    (h g s t C : ℤ) (hh : 2 ≤ h) (hg : 0 ≤ g) (hhalf : 2*g ≤ h)
    (ht : h ≤ t) (hs : s ≤ g*(h-2*g)+h-g) (hC : 3*(1+t) ≤ C) :
    0 < (h-2*g+1)*C+1-g-s := by
  have base := cut_vertex_k23_refined_target_arithmetic h g s t hh hg hhalf ht hs
  have coef : 0 ≤ h-2*g+1 := by omega
  have extra : 0 ≤ (h-2*g+1)*(C-3*(1+t)) :=
    mul_nonneg coef (by omega)
  nlinarith
