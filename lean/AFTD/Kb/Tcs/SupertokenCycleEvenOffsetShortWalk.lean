import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenWalkExchangeAfterMeeting
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_even_offset_short_walk

Topic: graphs   Node: 8adfb5fa9511

Provenance: helper lemma. Even-offset collision-profile step for Conjecture 4.5 of arXiv:2611.06275.

For a capacity-two antipodal interval profile with even normalized hole offset, exchanging the two marked destinations yields a walk of length at most km.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_even_offset_short_walk (m k l h t : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (even : h = 2*t)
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
  obtain ⟨w,p,q,meet,cost⟩ := supertoken_cycle_even_offset_meeting m k l h t hm hl bound even x y vac A e f ea fa e0 f0 pos neg profile
  obtain ⟨r,hr⟩ := supertoken_walk_exchange_after_meeting (cycleGraph (2*m+1)) x w y z e f meet swapped p q
  exact ⟨r,by omega⟩
