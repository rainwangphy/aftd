import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleReverseEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenCycleOddOffsetInteriorMeeting
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetShortWalk
import AFTD.Kb.Tcs.SupertokenWalkExchangeAfterMeeting
import AFTD.Kb.Tcs.SupertokenCycleOddOffsetBoundaryRouting
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_all_offsets_short_walk

Topic: graphs   Node: 65ca65cd3be0

Provenance: helper lemma. Independent routing argument for the odd-cycle diameter question, Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

Swapping the destinations of the two marked adjacent labels in any normalized collision interval on an odd cycle leaves a walk of at most km moves.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced

theorem supertoken_cycle_all_offsets_short_walk (m k l h : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (z : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (vac : k+1=(2*m+1)*2)
    (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e0 : x.val e=0) (f0 : x.val f= -1)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (swapped : ∀ i, z.val i=y.val (Equiv.swap e f i))
    (profile : ∀ v, (A.filter fun i => x.val i=v).card=
      if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x z, p.length ≤ k*m := by
  classical
  by_cases even : h%2=0
  · exact supertoken_cycle_even_offset_short_walk m k l h (h/2) hm hl bound (by omega) x y z vac A e f ea fa e0 f0 pos neg swapped profile
  by_cases maxBlock : l+2=2*m+1
  · exact supertoken_cycle_odd_offset_boundary_routing m k l h hm hl bound (by omega) maxBlock x y z vac A e f ea fa e0 f0 pos neg swapped profile
  have meet : ∃ (w : TokenCycleBalanced.C (2*m+1) k 2)
      (p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x w)
      (q : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk w y), w.val e=w.val f ∧ p.length+q.length=k*m := by
    by_cases rev : (l-1-h)%2=0
    · exact supertoken_cycle_reverse_even_offset_meeting m k l h hm hl bound rev x y vac A e f ea fa e0 f0 pos neg profile
    · exact supertoken_cycle_odd_offset_interior_meeting m k l h hm hl bound (by omega) (by omega) (by omega) x y vac A e f ea fa e0 f0 pos neg profile
  obtain ⟨w,p,q,eq,len⟩ := meet
  obtain ⟨r,rr⟩ := supertoken_walk_exchange_after_meeting (cycleGraph (2*m+1)) x w y z e f eq swapped p q
  exact ⟨r,by omega⟩
