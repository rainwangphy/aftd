import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rooted_exterior_gap_glue

Topic: graphs   Node: 70eb6d546bf9

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

Let n+1=a+b with a,b≥2. For two integer count pairs (N,H) and (M,J) satisfying the triangular lower bound on totals and the order bound on rooted counts, suppose one side has rooted count at least its order plus one and total plus rooted count at least its triangular number plus twice its order minus two. Then the glued total is at least the triangular number at n plus n−3.
-/

theorem rooted_exterior_gap_glue (a b n N H M J : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : n + 1 = a + b) (hN : a*(a+1) ≤ 2*N) (hH : a ≤ H)
    (hM : b*(b+1) ≤ 2*M) (hJ : b ≤ J)
    (h : (a+1 ≤ H ∧ a*(a+1)+4*a ≤ 2*N + 2*H + 4) ∨
      (b+1 ≤ J ∧ b*(b+1)+4*b ≤ 2*M + 2*J + 4)) :
    n*(n+1)+2*n ≤ 2*(N+M-1+(H-1)*(J-1))+6 := by
  rw [show n=a+b-1 by omega]
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · linarith only [k,hM,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb),
      mul_nonneg (show 0 ≤ H-1 by omega) (sub_nonneg.mpr hJ)]
  · linarith only [k,hN,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha),
      mul_nonneg (show 0 ≤ J-1 by omega) (sub_nonneg.mpr hH)]
