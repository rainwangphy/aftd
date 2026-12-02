import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleOneShortFromDirectionBranches
import AFTD.Kb.Tcs.SupertokenCycleOneShortSparseDirectionGeodesic
import AFTD.Kb.Tcs.SupertokenCycleOneShortNonsparseDirectionWalk

/-!
# supertoken_cycle_capacity_two_one_vacancy_one_short_walk

Topic: graphs   Node: 6dec42506af3

Provenance: helper lemma. Targeted high-density step for Conjecture 4.5 in arXiv:2611.06275. This is a proposed reduction based on the single-vacancy antipodal analysis.

On a capacity-two odd cycle with just one vacancy, one label has destination at distance m−1 and all others at distance m. The pair admits a walk of length at most km.
-/

theorem supertoken_cycle_capacity_two_one_vacancy_one_short_walk (m k : ℕ) (hm : 2 ≤ m)
    (vacancy : k+1=(2*m+1)*2)
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
    (e : Fin k) (short : (SimpleGraph.cycleGraph (2*m+1)).dist (x.val e) (y.val e)+1=m)
    (far : ∀ i, i≠e → (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m := by
  have vac : k+1=2*(2*m+1) := by omega
  exact supertoken_cycle_one_short_from_direction_branches m k hm x y e short far
    (supertoken_cycle_one_short_sparse_direction_geodesic m k hm vac x y e)
    (supertoken_cycle_one_short_nonsparse_direction_walk m k hm vac x y e)
