import AFTD.Prelude
import AFTD.Kb.Tcs.SubdividedTripodSameHubCancellationAndAdjacentSignal

/-!
# subdivided_tripod_bounded_early_hull_port_cancellation

Topic: graphs   Node: 9a3c9b7d2c1e

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

At six explicitly specified degree-two sites of the tripod with arms of lengths 1,4,8, a nonzero signed combination of both reflected truncated port products vanishes for all cutoff parameters over every commutative ring, after every common positive subdivision. The exterior response of two consecutive old edges instead has an explicit generically nonzero factorization.
-/

open RootedSubdivisionWitness RootedSubdivisionWitness.Branch
namespace BoundedHubWindow
def six {R : Type*} [AddGroup R] (f : Fin 6 → R) := f 0-f 1-f 2+f 3-f 4+f 5
def ports : Fin 6 → Branch × Branch := ![((two tip (one (one (one (one (one (one (one tip)))))))),(one (one tip))),((one (two tip (one (one (one (one (one (one (one tip))))))))),(one tip)),((two tip (one (one (one tip)))),(one (one (one (one (one (one tip))))))),((one (two tip (one (one (one tip))))),(one (one (one (one (one tip)))))),((one (one (one (one (two tip (one (one (one tip)))))))),(one (one tip))),((one (one (one (one (one (two tip (one (one (one tip))))))))),(one tip))]
def farther {R : Type*} [CommRing R] (c t : R) : R :=
  (response c t (one (one tip))*response c t (one (one (one (one (one (one (one tip)))))))+response c t (one (one tip))*response c t tip*response c t (one (one (one (one (one (one tip))))))+response c t (two tip (one (one (one (one (one (one (one tip))))))))*response c t tip)-(response c t (one tip)*response c t tip*response c t (one (one (one (one (one (one (one tip)))))))+response c t (one (two tip (one (one (one (one (one (one (one tip))))))))))-(response c t (one (one (one (one (one (one tip))))))*response c t (one (one (one tip)))+response c t (one (one (one (one (one (one tip))))))*response c t tip*response c t (one (one tip))+response c t (two tip (one (one (one tip))))*response c t (one (one (one (one tip)))))+(response c t (one (one (one (one (one tip)))))*response c t tip*response c t (one (one (one tip)))+response c t (one (two tip (one (one (one tip)))))*response c t (one (one (one tip))))-(response c t (one (one tip))*response c t (one (one (two tip (one (one (one tip))))))+response c t (one (one (one (one (two tip (one (one (one tip))))))))*response c t tip)+(response c t (one tip)*response c t (one (one (one (two tip (one (one (one tip)))))))+response c t (one (one (one (one (one (two tip (one (one (one tip))))))))))
private theorem identities {R : Type*} [CommRing R] (c t : R) :
    six (fun i => response c t (ports i).1*response c t (ports i).2)=0 ∧
    six (fun i => response c t (ports i).1+response c t (ports i).2)=0 ∧
    farther c t=c*t^2*(c-1)*(t+1)*(t^2+1)*(c+t-1) := by
  constructor
  · simp [six,ports,response]; ring
  constructor
  · simp [six,ports,response]; ring
  · simp [farther,response]; ring
end BoundedHubWindow

open RootedSubdivisionWitness BoundedHubWindow in
theorem subdivided_tripod_bounded_early_hull_port_cancellation {R : Type*} [CommRing R]
    (c t X Y : R) (k : ℕ) :
    let A := fun i : Fin 6 => response c t (stretch k (BoundedHubWindow.ports i).1)
    let B := fun i : Fin 6 => response c t (stretch k (BoundedHubWindow.ports i).2)
    let C := c*geom t (k+1)
    let T := t^(k+1)
    six (fun i => (A i-X)*(B i-Y)+(A i-Y)*(B i-X))=0 ∧
      farther C T=C*T^2*(C-1)*(T+1)*(T^2+1)*(C+T-1) := by
  dsimp only
  simp_rw [message]
  obtain ⟨root,side,far⟩:=identities (c*geom t (k+1)) (t^(k+1))
  refine ⟨?_,far⟩
  simp only [six] at root side ⊢
  linear_combination 2*root-(X+Y)*side
