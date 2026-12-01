import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_hole_pure_exit_chased_from_two_pure_guards

Topic: graphs   Node: 640d4a9e745e

Provenance: helper lemma. Structural pursuit step for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiment 46290.

In a graph without an induced six-vertex path, suppose p and q have the same pure antipodal cycle contacts, s has a different pure type, and p, q and s are pairwise nonadjacent neighbors of a vertex r outside the cycle neighborhood. If t is another neighbor of r, three cops on p, s and t capture a robber at q.
-/

theorem pk_free_six_hole_pure_exit_chased_from_two_pure_guards {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p q s t : V) (a b c : Fin 3) (ab : a≠b) (ca : c≠a) (cb : c≠b)
    (far : ∀ i, ¬G.Adj r (f i))
    (pa : Op606Pure.signature f a p) (qa : Op606Pure.signature f a q)
    (sb : Op606Pure.signature f b s) (rp : G.Adj r p) (rq : G.Adj r q)
    (rs : G.Adj r s) (rt : G.Adj r t) (pq : ¬G.Adj p q)
    (ps : ¬G.Adj p s) (qs : ¬G.Adj q s) :
    CopsCanWinFrom G 3 ![p,s,t] q := by
  apply CopsCanWinFrom.step _ _ ![p,s,r]
  · intro i; fin_cases i
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr rt.symm
  · intro z hz
    rcases hz with rfl|qz
    · exact Op606Rotation.covered_win ⟨2,.inr rq⟩
    · rcases Op606Pure.finish G hp f ab ca cb far pa qa sb rp rq rs pq ps qs qz with h|h|h
      · exact Op606Rotation.covered_win ⟨0,.inr h⟩
      · exact Op606Rotation.covered_win ⟨1,.inr h⟩
      · exact Op606Rotation.covered_win ⟨2,.inr h⟩
