import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.C

/-!
# pk_free_six_cop_bound_of_dominating_hole_without_adjacent_alternating_centers

Topic: graphs   Node: 3cdba8ceba14

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

Three cops suffice on a graph with no induced six-vertex path if it has a dominating induced six-cycle and no edge joining a vertex seeing precisely the three even cycle sites to a vertex seeing precisely the three odd ones.
-/

namespace Op606Parity

theorem flip {V : Type*} {G : SimpleGraph V} {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm

theorem cy {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G)
    (i j : Fin 6) (h : (SimpleGraph.cycleGraph 6).Adj i j) : G.Adj (f i) (f j) := f.map_rel_iff.mpr h

theorem ncy {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G)
    (i j : Fin 6) (h : ¬(SimpleGraph.cycleGraph 6).Adj i j) : ¬G.Adj (f i) (f j) := fun e => h (f.map_rel_iff.mp e)

theorem first {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    {r q : V} (rq : G.Adj r q)
    (r0 : ¬G.Adj r (f 0)) (r1 : G.Adj r (f 1)) (r2 : ¬G.Adj r (f 2))
    (r3 : G.Adj r (f 3)) (r4 : ¬G.Adj r (f 4)) (r5 : ¬G.Adj r (f 5))
    (q0 : ¬G.Adj q (f 0)) (q2 : ¬G.Adj q (f 2)) (q3 : ¬G.Adj q (f 3)) :
    G.Adj q (f 1) ∧ G.Adj q (f 4) ∧ ¬G.Adj q (f 5) := by
  by_cases q5 : G.Adj q (f 5)
  · exact False.elim (Op606Pure.path6 G hp (f 0) (f 5) q r (f 3) (f 2) (cy f 0 5 (by decide)) q5.symm rq.symm r3 (cy f 3 2 (by decide))
      (flip q0) (flip r0) (ncy f 0 3 (by decide)) (ncy f 0 2 (by decide)) (flip r5)
      (ncy f 5 3 (by decide)) (ncy f 5 2 (by decide)) q3 q2 r2)
  · by_cases q4 : G.Adj q (f 4)
    · by_cases q1 : G.Adj q (f 1)
      · exact ⟨q1,q4,q5⟩
      · exact False.elim (Op606Pure.path6 G hp (f 0) (f 1) (f 2) (f 3) (f 4) q (cy f 0 1 (by decide)) (cy f 1 2 (by decide)) (cy f 2 3 (by decide)) (cy f 3 4 (by decide)) q4.symm
          (ncy f 0 2 (by decide)) (ncy f 0 3 (by decide)) (ncy f 0 4 (by decide)) (flip q0) (ncy f 1 3 (by decide))
          (ncy f 1 4 (by decide)) (flip q1) (ncy f 2 4 (by decide)) (flip q2) (flip q3))
    · exact False.elim (Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) r q (cy f 0 5 (by decide)) (cy f 5 4 (by decide)) (cy f 4 3 (by decide)) r3.symm rq
        (ncy f 0 4 (by decide)) (ncy f 0 3 (by decide)) (flip r0) (flip q0) (ncy f 5 3 (by decide))
        (flip r5) (flip q5) (flip r4) (flip q4) (flip q3))

theorem second {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    {r q : V} (rq : G.Adj r q)
    (r0 : ¬G.Adj r (f 0)) (r1 : G.Adj r (f 1)) (r2 : ¬G.Adj r (f 2))
    (r3 : G.Adj r (f 3)) (r4 : ¬G.Adj r (f 4)) (r5 : ¬G.Adj r (f 5))
    (q0 : ¬G.Adj q (f 0)) (q1 : G.Adj q (f 1)) (q2 : ¬G.Adj q (f 2))
    (q3 : ¬G.Adj q (f 3)) (q4 : G.Adj q (f 4)) (q5 : ¬G.Adj q (f 5))
    {z : V} (qz : G.Adj q z) (hit : ∃ i, G.Adj z (f i))
    (z1 : ¬G.Adj z (f 1)) (z2 : ¬G.Adj z (f 2)) (z3 : ¬G.Adj z (f 3)) : False := by
  have close (z0 : ¬G.Adj z (f 0)) (z4 : ¬G.Adj z (f 4)) (z5 : ¬G.Adj z (f 5)) : False := by
    obtain ⟨i,hi⟩:=hit
    fin_cases i <;> contradiction
  by_cases z5 : G.Adj z (f 5)
  · exact Op606Pure.path6 G hp (f 3) (f 2) (f 1) q z (f 5) (cy f 3 2 (by decide)) (cy f 2 1 (by decide)) q1.symm qz z5
      (ncy f 3 1 (by decide)) (flip q3) (flip z3) (ncy f 3 5 (by decide)) (flip q2)
      (flip z2) (ncy f 2 5 (by decide)) (flip z1) (ncy f 1 5 (by decide)) q5
  · by_cases z0 : G.Adj z (f 0)
    · by_cases rz : G.Adj r z
      · exact Op606Pure.path6 G hp (f 2) (f 3) r z (f 0) (f 5) (cy f 2 3 (by decide)) r3.symm rz z0 (cy f 0 5 (by decide))
          (flip r2) (flip z2) (ncy f 2 0 (by decide)) (ncy f 2 5 (by decide)) (flip z3)
          (ncy f 3 0 (by decide)) (ncy f 3 5 (by decide)) r0 r5 z5
      · exact Op606Pure.path6 G hp (f 0) z q r (f 3) (f 2) z0.symm qz.symm rq.symm r3 (cy f 3 2 (by decide))
          (flip q0) (flip r0) (ncy f 0 3 (by decide)) (ncy f 0 2 (by decide)) (flip rz)
          z3 z2 q3 q2 r2
    · by_cases z4 : G.Adj z (f 4)
      · exact Op606Pure.path6 G hp (f 0) (f 1) (f 2) (f 3) (f 4) z (cy f 0 1 (by decide)) (cy f 1 2 (by decide)) (cy f 2 3 (by decide)) (cy f 3 4 (by decide)) z4.symm
          (ncy f 0 2 (by decide)) (ncy f 0 3 (by decide)) (ncy f 0 4 (by decide)) (flip z0) (ncy f 1 3 (by decide))
          (ncy f 1 4 (by decide)) (flip z1) (ncy f 2 4 (by decide)) (flip z2) (flip z3)
      · by_cases rz : G.Adj r z
        · exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) r z (cy f 0 5 (by decide)) (cy f 5 4 (by decide)) (cy f 4 3 (by decide)) r3.symm rz
            (ncy f 0 4 (by decide)) (ncy f 0 3 (by decide)) (flip r0) (flip z0) (ncy f 5 3 (by decide))
            (flip r5) (flip z5) (flip r4) (flip z4) (flip z3)
        · exact close z0 z4 z5

theorem wins_missing {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (dom : ∀ z, ∃ i, G.Adj z (f i)) (C : Fin 3 → V)
    (at0 : ∃ i, C i=f 0) (at2 : ∃ i, C i=f 2) (at4 : ∃ i, C i=f 4)
    (r : V) (r5 : ¬G.Adj r (f 5)) : CopsCanWinFrom G 3 C r := by
  classical
  by_contra lose
  have absent {D : Fin 3 → V} {x s : V} (safe : ¬Op606Train.covered G D x) (present : ∃ i,D i=s) : ¬G.Adj x s := by
    obtain ⟨i,hi⟩:=present; exact fun e => safe ⟨i,.inr (hi ▸ e.symm)⟩
  have initial : ¬Op606Train.covered G C r := fun h => lose (Op606Rotation.covered_win h)
  have r0:=absent initial at0; have r2:=absent initial at2; have r4:=absent initial at4
  have one : G.Adj r (f 1) ∨ G.Adj r (f 3) := by
    obtain ⟨i,hi⟩:=dom r; fin_cases i <;> tauto
  have r1 : G.Adj r (f 1) := by
    by_contra r1
    have r3:=one.resolve_left r1
    exact Op606Pure.path6 G hp r (f 3) (f 2) (f 1) (f 0) (f 5) r3 (cy f 3 2 (by decide))
      (cy f 2 1 (by decide)) (cy f 1 0 (by decide)) (cy f 0 5 (by decide))
      r2 r1 r0 r5 (ncy f 3 1 (by decide)) (ncy f 3 0 (by decide)) (ncy f 3 5 (by decide))
      (ncy f 2 0 (by decide)) (ncy f 2 5 (by decide)) (ncy f 1 5 (by decide))
  have r3 : G.Adj r (f 3) := by
    by_contra r3
    exact Op606Pure.path6 G hp r (f 1) (f 2) (f 3) (f 4) (f 5) r1 (cy f 1 2 (by decide))
      (cy f 2 3 (by decide)) (cy f 3 4 (by decide)) (cy f 4 5 (by decide))
      r2 r3 r4 r5 (ncy f 1 3 (by decide)) (ncy f 1 4 (by decide)) (ncy f 1 5 (by decide))
      (ncy f 2 4 (by decide)) (ncy f 2 5 (by decide)) (ncy f 3 5 (by decide))
  obtain ⟨a,ha⟩:=at0; obtain ⟨b,hb⟩:=at2; obtain ⟨c,hc⟩:=at4
  have neq {i j : Fin 3} {s t : Fin 6} (h : C i=f s) (g : C j=f t) (st : s≠t) : i≠j := by
    rintro rfl; exact st (f.injective (h.symm.trans g))
  have ac:=neq ha hc (by decide); have bc:=neq hb hc (by decide); have ba:=neq hb ha (by decide)
  let D:=Function.update C c (f 3)
  have d0 : D a=f 0 := (Function.update_of_ne ac _ _).trans ha
  have d2 : D b=f 2 := (Function.update_of_ne bc _ _).trans hb
  have d3 : D c=f 3 := Function.update_self ..
  let E:=Function.update D a (f 1)
  have e1 : E a=f 1 := Function.update_self ..
  have e2 : E b=f 2 := (Function.update_of_ne ba _ _).trans d2
  have e3 : E c=f 3 := (Function.update_of_ne (Ne.symm ac) _ _).trans d3
  apply lose
  apply CopsCanWinFrom.step _ _ D
  · intro i; by_cases h : i=c
    · subst i; exact .inr (by rw [hc,d3]; exact cy f 4 3 (by decide))
    · exact .inl (Function.update_of_ne h _ _)
  intro q move
  by_cases safe : Op606Train.covered G D q
  · exact Op606Rotation.covered_win safe
  have q0:=absent safe ⟨a,d0⟩; have q2:=absent safe ⟨b,d2⟩; have q3:=absent safe ⟨c,d3⟩
  have rq:=move.resolve_left (fun e => q3 (e ▸ r3))
  obtain ⟨q1,q4,q5⟩:=first G hp f rq r0 r1 r2 r3 r4 r5 q0 q2 q3
  apply CopsCanWinFrom.step _ _ E
  · intro i; by_cases h : i=a
    · subst i; exact .inr (by rw [d0,e1]; exact cy f 0 1 (by decide))
    · exact .inl (Function.update_of_ne h _ _)
  intro z mv; apply Op606Rotation.covered_win
  by_contra safeZ
  have z1:=absent safeZ ⟨a,e1⟩; have z2:=absent safeZ ⟨b,e2⟩; have z3:=absent safeZ ⟨c,e3⟩
  have qz:=mv.resolve_left (fun e => z1 (e ▸ q1))
  exact second G hp f rq r0 r1 r2 r3 r4 r5 q0 q1 q2 q3 q4 q5 qz (dom z) z1 z2 z3

theorem signature_of_loss {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (dom : ∀ z, ∃ i, G.Adj z (f i)) (C : Fin 3 → V)
    (occupied : ∀ i : Fin 6, i.val%2=0 → ∃ j, C j=f i)
    (r : V) (lose : ¬CopsCanWinFrom G 3 C r) : ∀ i : Fin 6, G.Adj r (f i) ↔ i.val%2=1 := by
  intro i
  constructor
  · intro adj
    by_contra! ne
    obtain ⟨j,hj⟩:=occupied i (by omega)
    exact lose (Op606Rotation.covered_win ⟨j,.inr (hj ▸ adj.symm)⟩)
  · intro odd
    by_contra non
    have shift : ∀ a : Fin 6, a.val%2=1 → ∃ t : Fin 6, 5+t=a ∧ ∀ j : Fin 6, j.val%2=0 → (j+t).val%2=0 := by decide
    obtain ⟨t,why,keep⟩:=shift i odd
    let g:=Op606Rotation.turn f t
    have d z : ∃ j, G.Adj z (g j) := by
      obtain ⟨j,hj⟩:=dom z; exact ⟨j-t,by change G.Adj z (f (j-t+t)); simpa using hj⟩
    exact lose (wins_missing G hp g d C (occupied _ (keep 0 (by decide))) (occupied _ (keep 2 (by decide)))
      (occupied _ (keep 4 (by decide))) r (by change ¬G.Adj r (f (5+t)); rw [why]; exact non))

end Op606Parity

theorem pk_free_six_cop_bound_of_dominating_hole_without_adjacent_alternating_centers {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (dom : ∀ z, (∃ i, z=f i) ∨ ∃ i, G.Adj z (f i))
    (sep : ∀ x y, (∀ i : Fin 6, G.Adj x (f i) ↔ i.val%2=1) →
      (∀ i : Fin 6, G.Adj y (f i) ↔ i.val%2=0) → ¬G.Adj x y) : HasCopWinStrategy G 3 := by
  classical
  have d z : ∃ i, G.Adj z (f i) := by
    rcases dom z with ⟨i,rfl⟩|hit
    · have nbr : ∀ i : Fin 6, ∃ j, (SimpleGraph.cycleGraph 6).Adj i j := by decide
      obtain ⟨j,h⟩:=nbr i; exact ⟨j,f.map_rel_iff.mpr h⟩
    · exact hit
  let a : Fin 3 → Fin 6 := ![0,2,4]
  let C (i : Fin 3):=f (a i)
  let g:=Op606Rotation.turn f (1 : Fin 6)
  let D (i : Fin 3):=g (a i)
  have allEven : ∀ i : Fin 6, i.val%2=0 → ∃ j, a j=i := by decide
  have occ (h : SimpleGraph.cycleGraph 6 ↪g G) (i : Fin 6) (e : i.val%2=0) : ∃ j, h (a j)=h i := by
    obtain ⟨j,hj⟩:=allEven i e; exact ⟨j,congrArg h hj⟩
  refine ⟨C,?_⟩
  intro r
  by_contra lose
  have odd:=Op606Parity.signature_of_loss G hp f d C (occ f) r lose
  have step : ∀ i : Fin 3,D i=C i ∨ G.Adj (C i) (D i) := by
    intro i; right; apply f.map_rel_iff.mpr
    change (SimpleGraph.cycleGraph 6).Adj (a i) (a i+1); fin_cases i <;> decide
  have bad : ∃ q, (q=r ∨ G.Adj r q) ∧ ¬CopsCanWinFrom G 3 D q := by
    by_contra! no; exact lose (.step _ _ D step no)
  obtain ⟨q,mq,lost⟩:=bad
  have dg z : ∃ i, G.Adj z (g i) := by
    obtain ⟨i,h⟩:=d z; exact ⟨i-1,by change G.Adj z (f (i-1+1)); simpa using h⟩
  have sig:=Op606Parity.signature_of_loss G hp g dg D (occ g) q lost
  have swap : ∀ i : Fin 6, (i-1).val%2=1 ↔ i.val%2=0 := by decide
  have even (i : Fin 6) : G.Adj q (f i) ↔ i.val%2=0 := by
    have h:=sig (i-1); change G.Adj q (f (i-1+1)) ↔ _ at h
    simpa only [sub_add_cancel] using h.trans (swap i)
  have rq:=mq.resolve_left (fun e => by
    have h:= (odd 0).mp (e ▸ (even 0).mpr (by decide))
    exact (by decide : ¬(0 : Fin 6).val%2=1) h)
  exact sep r q odd even rq
