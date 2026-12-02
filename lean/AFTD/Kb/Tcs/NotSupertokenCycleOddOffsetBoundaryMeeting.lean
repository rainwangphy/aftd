import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleOddBoundaryMeetingCounterexample

/-!
# not_supertoken_cycle_odd_offset_boundary_meeting

Topic: graphs   Node: b0ed0ff70041

Provenance: helper lemma. Concrete five-cycle refutation of a proposed routing lemma for arXiv:2611.06275, Conjecture 4.5.

The proposed maximal-block antipodal meeting statement is false: the specified five-cycle endpoints admit no such meeting on an eighteen-move walk.
-/

open SimpleGraph Finset Fin.CommRing

theorem not_supertoken_cycle_odd_offset_boundary_meeting : ¬ (∀ (m k t : ℕ) (hm : 2 ≤ m) (ht : t+1 ≤ m)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2})
    (vac : k+1=(2*m+1)*2)
    (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e0 : x.val e=0) (f0 : x.val f= -1)
    (pos : ∀ i∈A, y.val i=x.val i+Fin.ofNat (2*m+1) m)
    (neg : ∀ i∉A, y.val i=x.val i-Fin.ofNat (2*m+1) m)
    (one : ∀ v : Fin (2*m+1), v ≠ (⟨2*t+2, by omega⟩ : Fin (2*m+1)) →
      (A.filter fun i => x.val i=v).card = 1)
    (two : (A.filter fun i => x.val i=(⟨2*t+2, by omega⟩ : Fin (2*m+1))).card = 2),
    ∃ (z : {g : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2})
      (p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x z)
      (q : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk z y),
      z.val e=z.val f ∧ p.length+q.length=k*m) := by
  intro h
  let x : {g : Fin 9→Fin 5 // ∀ v, (univ.filter fun i => g i=v).card ≤ 2} :=
    ⟨![0,4,1,2,2,3,0,3,4],by decide⟩
  let y : {g : Fin 9→Fin 5 // ∀ v, (univ.filter fun i => g i=v).card ≤ 2} :=
    ⟨![2,1,3,4,4,0,3,1,2],by decide⟩
  let A : Finset (Fin 9) := univ.filter (fun i => i.val < 6)
  obtain ⟨z,p,q,meet,len⟩ := h 2 9 0 (by decide) (by decide) x y (by decide) A 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have no := supertoken_cycle_odd_boundary_meeting_counterexample z p q meet
  apply no
  simpa using len
