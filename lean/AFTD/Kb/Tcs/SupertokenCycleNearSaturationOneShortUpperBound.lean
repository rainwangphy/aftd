import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphNearSaturationOneVacancyRestriction
import AFTD.Kb.Tcs.SupertokenCycleOneVacancyOneShortUpperBound
import AFTD.Kb.Tcs.SupertokenCycleNearSaturationAntipodalDistance
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# supertoken_cycle_near_saturation_one_short_upper_bound

Topic: graphs   Node: 512cd8309798

Provenance: original. Related work: Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

Let m≥2, s≥2 and k,h be natural numbers with 0<h, 2h≤s and k+h=(2m+1)s. Let x,y be capacity-s configurations for k distinguishable labels on the (2m+1)-cycle. Assume a designated label e has base-cycle endpoint distance m−1 and every label distinct from e has base-cycle endpoint distance m. There is a walk from x to y in the labelled capacity-s supertoken graph of length at most km.
-/

open Finset SimpleGraph TokenCycleBalanced

theorem supertoken_cycle_near_saturation_one_short_upper_bound (m k s h : ℕ) (hm : 2 ≤ m)
    (hh : 0<h) (near : 2*h ≤ s) (tot : k+h=(2*m+1)*s)
    (x y : TokenCycleBalanced.C (2*m+1) k s) (e : Fin k)
    (short : (cycleGraph (2*m+1)).dist (x.val e) (y.val e)+1=m)
    (far : ∀ i,i≠e → (cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) :
    ∃ w : (supertoken_graph (cycleGraph (2*m+1)) k s).Walk x y,w.length ≤ k*m := by
  classical
  apply supertoken_graph_near_saturation_one_vacancy_restriction (cycleGraph (2*m+1)) m s k h hh near tot x y
  intro a j ha sz f X Y coords
  by_cases contains : ∃ i,f i=e
  · obtain ⟨i,eq⟩ := contains
    apply supertoken_cycle_one_vacancy_one_short_upper_bound m hm a j ha sz X Y i
    · simpa only [(coords i).1,(coords i).2,eq] using short
    · intro t ne; rw [(coords t).1,(coords t).2]
      apply far; intro p; exact ne (f.injective (p.trans eq.symm))
  · have allfar (i) : (cycleGraph (2*m+1)).dist (X.val i) (Y.val i)=m := by
      rw [(coords i).1,(coords i).2]; exact far _ (fun eq => contains ⟨i,eq⟩)
    let H := supertoken_graph (cycleGraph (2*m+1)) j a
    have dst := supertoken_cycle_near_saturation_antipodal_distance m j a (by omega) ha (by omega) (by omega) X Y allfar
    have jr : 0<j := by
      have big := Nat.mul_le_mul_left (2*m+1) ha; omega
    have reach : H.Reachable X Y := by
      by_contra no
      have zero := H.dist_eq_zero_of_not_reachable no
      change H.dist X Y=j*m at dst
      have := Nat.mul_pos jr (by omega : 0 < m); omega
    obtain ⟨w,len⟩ := reach.exists_walk_length_eq_dist
    exact ⟨w,by rw [len,dst]⟩
