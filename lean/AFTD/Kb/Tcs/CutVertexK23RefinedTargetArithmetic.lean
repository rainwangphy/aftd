import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cut_vertex_k23_refined_target_arithmetic

Topic: graphs   Node: b50d7f008d1f

Provenance: helper lemma. Arithmetic kernel for the terminal-block and complete-bipartite reduction toward arXiv:2612.00029, Conjecture 1.

For integers h,g,s,t with h≥2, g≥0, 2g≤h, h≤t, and s≤g(h−2g)+h−g, the expression (h−2g+1)3(1+t)+1−g−s is positive.
-/

theorem cut_vertex_k23_refined_target_arithmetic
    (h g s t : ℤ) (hh : 2 ≤ h) (hg : 0 ≤ g) (hhalf : 2*g ≤ h)
    (ht : h ≤ t) (hs : s ≤ g*(h-2*g)+h-g) :
    0 < (h-2*g+1)*3*(1+t)+1-g-s := by
  have dpos : 0 ≤ h-2*g := by omega
  have coef : 0 ≤ 3+3*t-g := by omega
  have prod : 0 ≤ (h-2*g)*(3+3*t-g) := mul_nonneg dpos coef
  nlinarith
