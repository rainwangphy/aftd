import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_singleton_deep_robber_of_four_consecutive_contacts

Topic: graphs   Node: 5a5be642dc18

Provenance: helper lemma. Structural reduction for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 46160 and 46163.

In a connected six-vertex-path-free graph with an induced six-cycle and a robber outside and nonadjacent to the cycle, suppose every neighbor of the robber touches the cycle. If some robber neighbor touches exactly four consecutive cycle sites, three cops starting on sites 3, 4, 5 can force capture.
-/

namespace IN1357Four

theorem zero {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (y : V) (ry : G.Adj r y) (ys : Op606Force.sign f y 15) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  by_contra lose
  obtain ⟨q,rq,yq,m1,m4⟩:=Op606Impure.two_sites hp f r far single lose y ry 1 4 (by decide)
  have types := Op606Force.next_shape hp f far 2 ys ry rq yq (single q rq)
    (fun e => m1 e.symm) (fun e => m4 e.symm)
  rcases types with qs|⟨_,qs⟩
  · exact Op606Impure.opp_15_0 hp f r q y far single
      (Op606Impure.two_sites hp f r far single lose) rq ry qs ys (fun e => yq e.symm)
  · have shape : ∀ i : Fin 6, (13:Nat).testBit i.val=true ↔ i=0 ∨ i=3+0 ∨ i=2 := by decide
    have sig : ∀ i : Fin 6, G.Adj q (f i) ↔ i=0 ∨ i=3+0 ∨ i=2 := by
      intro i; exact (qs i).trans (shape i)
    exact lose (pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes
      G hc hp f r far single q rq 0 2 (by decide) (by decide) sig)

end IN1357Four

theorem pk_free_six_hole_singleton_deep_robber_of_four_consecutive_contacts {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (y : V) (ry : G.Adj r y) (s : Fin 6)
    (ys : Op606Force.sign (Op606Rotation.turn f s) y 15) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  by_contra lose
  let g := Op606Rotation.turn f s
  have far' (i : Fin 6) : r≠g i ∧ ¬G.Adj r (g i) := far (i+s)
  have single' z (e : G.Adj r z) : ∃ j, G.Adj z (g j) := by
    obtain ⟨j,h⟩:=single z e
    exact ⟨j-s,by change G.Adj z (f (j-s+s)); simpa only [sub_add_cancel] using h⟩
  have lost := Op606GateCount.turn_loses G (by decide) hp f r far single lose s
  exact lost (IN1357Four.zero G hc hp g r far' single' y ry ys)
