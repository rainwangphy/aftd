import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfFourConsecutiveContacts
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeHoleSingletonLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleTightArcHasBothEndpoints
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_singleton_loss_every_exit_misses_each_pure_type

Topic: graphs   Node: d186137d70bb

Provenance: helper lemma. Structural reduction for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 46160 and 46172.

In a connected six-vertex-path-free graph with an induced six-cycle and a robber outside its closed neighborhood whose neighbors all touch the cycle, suppose three consecutive cycle cops lose. For every neighbor of the robber and each antipodal pair of cycle sites, there is a distinct nonadjacent neighbor whose only cycle contacts are exactly that pair.
-/

namespace IN1357Double

theorem zero {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r)
    (p : V) (rp : G.Adj r p) :
    ∃ q, q≠p ∧ ¬G.Adj p q ∧ G.Adj r q ∧ Op606Force.sign f q 9 := by
  classical
  let S : Finset (Fin 6) := Finset.univ.filter (fun i => i.val ≤ 3)
  have sz : S.card=4 := by decide
  obtain ⟨q,rq,qp,pq,subset⟩:=pk_free_hole_singleton_loss_exit_on_any_four_sites G
    (by decide) hp f r far single lose S sz p rp
  have hit := single q rq
  have arc (j : Fin 6) (h : G.Adj q (f j)) : j.val ≤ 3 := by
    have h' := subset j h
    simpa [S] using h'
  let P : SimpleGraph.pathGraph 2 ↪g G := {
    toFun := ![r,q]
    inj' := by
      have h:=rq.ne; intro i j eq; fin_cases i <;> fin_cases j <;> simp_all
    map_rel_iff' := by
      have h:=rq.symm; intro i j
      change G.Adj (![r,q] i) (![r,q] j) ↔ (SimpleGraph.pathGraph 2).Adj i j
      fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj] }
  obtain ⟨left,right⟩ := pk_free_hole_tight_arc_has_both_endpoints G
    (by decide : 0<2) (by decide : 2+1<6) hp f P
    (fun i j => by fin_cases i; exact (far j).1; exact fun eq => (far j).2 (eq ▸ rq))
    1 (by decide) (fun i j e => by fin_cases i; exact ((far j).2 e).elim; rfl) hit arc
  let Q := Op606Force.number f q
  have qs : Op606Force.sign f q Q.val := Op606Force.numbered f q
  have bound : ∀ n : Fin 64, n.val.testBit 0=true → n.val.testBit 3=true →
      (∀ j : Fin 6, n.val.testBit j.val=true → j.val≤3) →
      n.val=9 ∨ n.val=11 ∨ n.val=13 ∨ n.val=15 := by decide
  have types := bound Q ((qs 0).mp left) ((qs 3).mp right)
    (fun j h => arc j ((qs j).mpr h))
  rcases types with e|e|e|e
  · exact ⟨q,qp,pq,rq,by simpa only [e] using qs⟩
  · have hshape : ∀ i : Fin 6, (11:Nat).testBit i.val=true ↔ i=0 ∨ i=3+0 ∨ i=1 := by decide
    have qsig : Op606Force.sign f q 11 := by simpa only [e] using qs
    have sig : ∀ i : Fin 6, G.Adj q (f i) ↔ i=0 ∨ i=3+0 ∨ i=1 := by
      intro i; exact (qsig i).trans (hshape i)
    exact (lose (pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes
      G hc hp f r far single q rq 0 1 (by decide) (by decide) sig)).elim
  · have hshape : ∀ i : Fin 6, (13:Nat).testBit i.val=true ↔ i=0 ∨ i=3+0 ∨ i=2 := by decide
    have qsig : Op606Force.sign f q 13 := by simpa only [e] using qs
    have sig : ∀ i : Fin 6, G.Adj q (f i) ↔ i=0 ∨ i=3+0 ∨ i=2 := by
      intro i; exact (qsig i).trans (hshape i)
    exact (lose (pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes
      G hc hp f r far single q rq 0 2 (by decide) (by decide) sig)).elim
  · have gs : Op606Force.sign f q 15 := by simpa only [e] using qs
    exact (lose (IN1357Four.zero G hc hp f r far single q rq gs)).elim

end IN1357Double

theorem pk_free_six_hole_singleton_loss_every_exit_misses_each_pure_type {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (a : Fin 3)
    (p : V) (rp : G.Adj r p) :
    ∃ q, q≠p ∧ ¬G.Adj p q ∧ G.Adj r q ∧ Op606Pure.signature f a q := by
  let s:=Op606Pure.base a
  let g:=Op606Rotation.turn f s
  have far' (i : Fin 6) : r≠g i ∧ ¬G.Adj r (g i) := far (i+s)
  have single' z (e : G.Adj r z) : ∃ j, G.Adj z (g j) := by
    obtain ⟨j,h⟩:=single z e
    exact ⟨j-s,by change G.Adj z (f (j-s+s)); simpa only [sub_add_cancel] using h⟩
  obtain ⟨q,qp,pq,rq,qs⟩:=IN1357Double.zero G hc hp g r far' single'
    (Op606GateCount.turn_loses G (by decide) hp f r far single lose s) p rp
  have transfer (z : V) (zs : Op606Force.sign g z 9) : Op606Pure.signature f a z := by
    intro i
    have h := zs (i-s)
    have ar : ∀ (a : Fin 3) (i : Fin 6), (9:Nat).testBit (i-Op606Pure.base a).val=true ↔ Op606Pure.grp i=a := by decide
    change G.Adj z (f (i-s+s)) ↔ _ at h
    simpa only [sub_add_cancel] using h.trans (ar a i)
  exact ⟨q,qp,pq,rq,transfer q qs⟩
