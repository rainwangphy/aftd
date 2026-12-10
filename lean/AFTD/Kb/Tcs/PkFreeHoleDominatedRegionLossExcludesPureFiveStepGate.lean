import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossRequiresPureThreeStepGate
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_dominated_region_loss_excludes_pure_five_step_gate

Topic: graphs   Node: 8c2880789d3e

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. A boundary gate with contacts 0 and 5 against the dominating gate with contacts 0 and 3.

Let k be at least eight and fix an induced k-cycle in a connected graph with no induced path on k vertices. Let R be a preconnected set of vertices outside and nonadjacent to the cycle. Every vertex outside R adjacent to R touches the cycle, and some vertex dominates R. Suppose k−3 cops on the cycle sites 3 through k−1 lose against a robber in R. Then no vertex outside R with a neighbor in R has cycle neighborhood exactly the sites 0 and 5.
-/

namespace Op606FiveStep
open Op606Long

theorem sig_of_contacts {V : Type*} {G : SimpleGraph V} {t : Nat}
    (f : SimpleGraph.cycleGraph (8+t) ↪g G) (p : V) (a : Nat) (ha : a≤6) (M : Nat)
    (hM : ∀ i : Fin 8, M.testBit i.val=true ↔ i.val=0 ∨ i.val=a)
    (sig : ∀ i : Fin (8+t), G.Adj p (f i) ↔ i.val=0 ∨ i.val=a) :
    signature (n:=8) (t:=t) f p M := by
  refine ⟨fun i => ?_,fun j h => ?_⟩
  · rw [sig,hM]
    have:=i.isLt
    dsimp only [site]
    split_ifs <;> omega
  · have:=(sig _).mp h
    dsimp only [fill] at this
    omega

theorem no_gate {V : Type*} {G : SimpleGraph V} {t : Nat}
    (hp : IsPkFree G (8+t)) (f : SimpleGraph.cycleGraph (8+t) ↪g G) (x p q : V)
    (far : ∀ i, ¬G.Adj x (f i)) (xp : G.Adj x p) (xq : G.Adj x q)
    (ps : ∀ i : Fin (8+t), G.Adj p (f i) ↔ i.val=0 ∨ i.val=3)
    (qs : ∀ i : Fin (8+t), G.Adj q (f i) ↔ i.val=0 ∨ i.val=5) : False := by
  have sp:=sig_of_contacts f p 3 (by omega) 9 (by decide) ps
  have sq:=sig_of_contacts f q 5 (by omega) 33 (by decide) qs
  by_cases pq : G.Adj p q
  · exact certificate (by omega) hp f x p q far xp xq sp sq (ad:=true) (by simp [pq])
      ![(.site 1),(.site 2),(.site 3),.left,.right,(.site 5),(.site 6),(.site 7)] (by decide)
      (.inr ⟨6,by decide,by decide⟩)
  · exact certificate (by omega) hp f x p q far xp xq sp sq (ad:=false) (by simp [pq])
      ![(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide)
      (.inr ⟨6,by decide,by decide⟩)

end Op606FiveStep

theorem pk_free_hole_dominated_region_loss_excludes_pure_five_step_gate {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) {k : Nat} [NeZero k] (hk : 8≤k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) :
    ¬∃ q, q∉R ∧ (∃ x∈R, G.Adj x q) ∧ ∀ i : Fin k, G.Adj q (f i) ↔ i.val=0 ∨ i.val=5 := by
  rintro ⟨q,-,⟨x,hx,xq⟩,qs⟩
  obtain ⟨p,-,full,ps⟩:=Op606Dominated.zero (by omega) hc hp f R conn far boundary dom r hr lose
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  exact Op606FiveStep.no_gate hp f x p q (fun i => (far x hx i).2) (full x hx).symm xq ps qs
