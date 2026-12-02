import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleOddBoundaryShiftToSparseClasses
import AFTD.Kb.Tcs.SupertokenCycleTwoClassParkedCompletion

/-!
# supertoken_cycle_odd_offset_boundary_routing

Topic: graphs   Node: fa22cdbc2af8

Provenance: helper lemma. Collision-profile routing step for Conjecture 4.5 of arXiv:2611.06275.

For the stated capacity-two antipodal interval profile at the maximal block length and odd hole offset, exchanging the two marked destinations yields endpoints connected by a walk of at most km moves.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_odd_offset_boundary_routing (m k l h : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (odd_h : h % 2 = 1) (boundary : l+2 = 2*m+1)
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
  obtain ⟨g,F,w,p,_,_,_,_,_,_,posW,negW,cW,dW,cZ,hole,cost⟩ :=
    supertoken_cycle_odd_boundary_shift_to_sparse_classes m k l h hm hl bound odd_h boundary x y z vac A e f ea fa e0 f0 pos neg swapped profile
  let r (i : Fin k) : ℕ := if i=e ∨ (i∈F ∧ i≠g) then 1 else 0
  obtain ⟨q,len⟩ := supertoken_cycle_two_class_parked_completion (2*m+1) k m (by omega) (by omega) (by omega) w z (A \ {f,g}) r
    (fun i => by dsimp [r]; split <;> decide) posW negW cW dW cZ hole
  refine ⟨p.append q,?_⟩
  rw [Walk.length_append,len]
  exact le_of_eq cost
