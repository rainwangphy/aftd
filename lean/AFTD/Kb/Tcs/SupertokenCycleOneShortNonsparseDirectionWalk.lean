import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.CyclicOneShortNonsparseProfile
import AFTD.Kb.Tcs.SupertokenWalkExchangeAfterMeeting
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetShortWalk
import AFTD.Kb.Tcs.SupertokenCycleOneShortNonsparseReduceToNormalized
import AFTD.Kb.Tcs.SupertokenCycleOneShortNonsparseNormalizedWalk

/-!
# supertoken_cycle_one_short_nonsparse_direction_walk

Topic: graphs   Node: 0a470600edfc

Provenance: helper lemma. Nonsparse branch of the single-vacancy, one-short case of Conjecture 4.5 in arXiv:2611.06275.

At capacity two and with one vacancy, when exactly one label has a prescribed displacement one step shorter than antipodal and each of the two directed classes has a repeated source or target, the given endpoints can be connected in at most km steps.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_one_short_nonsparse_direction_walk (m k : ℕ) (hm : 2 ≤ m) (vac : k+1=2*(2*m+1))
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
    (e : Fin k) (d : Fin k→Bool)
    (goal : ∀ i,
      let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
      y.val i=if d i then x.val i+t else x.val i-t)
    (nonsparse : ∀ b : Bool, ¬ ((∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
      ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j)) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m := by
  exact supertoken_cycle_one_short_nonsparse_reduce_to_normalized m k hm vac
    (supertoken_cycle_one_short_nonsparse_normalized_walk m k hm vac) x y e d goal nonsparse
