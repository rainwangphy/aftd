import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleOneVacancyOneShortReduction
import AFTD.Kb.Tcs.SupertokenCycleCapacityTwoOneVacancyOneShortWalk
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_one_vacancy_one_short_upper_bound

Topic: graphs   Node: a6c05990ea01

Provenance: original. Related work: Independent routing argument for the odd-cycle diameter question, Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On every odd cycle of length 2m+1 with m at least two, any capacity s at least two, and one vacancy, if exactly one label travels distance m−1 and every other label travels distance m between the specified endpoints, a labelled walk of at most km moves exists.
-/

theorem supertoken_cycle_one_vacancy_one_short_upper_bound (m : ℕ) (hm : 2 ≤ m)
    (s k : ℕ) (hs : 2 ≤ s) (vacancy : k+1=(2*m+1)*s)
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ s})
    (e : Fin k) (short : (SimpleGraph.cycleGraph (2*m+1)).dist (x.val e) (y.val e)+1=m)
    (far : ∀ i, i≠e → (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) :
    ∃p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k s).Walk x y,p.length ≤ k*m := by
  apply supertoken_cycle_one_vacancy_one_short_reduction m hm _ s k hs vacancy x y e short far
  intro j hj X Y t h₁ h₂
  exact supertoken_cycle_capacity_two_one_vacancy_one_short_walk m j hm hj X Y t h₁ h₂
