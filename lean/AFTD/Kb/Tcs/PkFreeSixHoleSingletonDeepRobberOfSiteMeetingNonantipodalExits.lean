import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeSixCopBoundOfDominatingHoleWithoutAdjacentAlternatingCenters
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_singleton_deep_robber_of_site_meeting_nonantipodal_exits

Topic: graphs   Node: 4d6270cfc3f1

Provenance: helper lemma. OP-606, arXiv:2610.36290; experiments 45884–45886 and 45888.

Three cops on three consecutive sites of an induced six-cycle in a connected graph without an induced six-vertex path can capture an exterior robber beyond the closed neighborhood of that cycle if every exit missing site 0 meets exactly one antipodal pair. The other exits can have any cycle contacts that include site 0. The exits are the neighbors of the robber.
-/

namespace Op606Anchor

open Op606Pure

theorem finish1 {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    {r p u q z : V} (far : ∀ i, ¬G.Adj r (f i)) (pa : signature f 1 p) (ua : signature f 2 u)
    (qa : signature f 1 q) (rp : G.Adj r p) (ru : G.Adj r u) (rq : G.Adj r q)
    (pu : ¬G.Adj p u) (pq : ¬G.Adj p q) (uq : ¬G.Adj u q) (qz : G.Adj q z) :
    G.Adj (f 1) z ∨ G.Adj r z ∨ G.Adj p z := by
  by_contra! miss
  obtain ⟨z1,rz,pz⟩ := miss
  have rev {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm
  by_cases h5 : G.Adj (f 5) z
  · by_cases h2 : G.Adj (f 2) z
    · exact Op606Pure.path6 G hp (f 5) z (f 2) (f 1) p r
        h5 (h2).symm (Op606Parity.cy f 2 1 (by decide))
        ((pa 1).mpr (by decide)).symm (rp).symm (Op606Parity.ncy f 5 2 (by decide))
        (Op606Parity.ncy f 5 1 (by decide)) (fun e => (by decide : grp 5 ≠ 1) ((pa 5).mp e.symm)) (rev (far 5))
        (rev z1) (rev pz) (rev rz)
        (fun e => (by decide : grp 2 ≠ 1) ((pa 2).mp e.symm)) (rev (far 2)) (rev (far 1))
    · by_cases h3 : G.Adj (f 3) z
      · exact Op606Pure.path6 G hp (f 2) (f 3) z q r p
          (Op606Parity.cy f 2 3 (by decide)) h3 (qz).symm
          (rq).symm rp h2
          (fun e => (by decide : grp 2 ≠ 1) ((qa 2).mp e.symm)) (rev (far 2)) (fun e => (by decide : grp 2 ≠ 1) ((pa 2).mp e.symm))
          (fun e => (by decide : grp 3 ≠ 1) ((qa 3).mp e.symm)) (rev (far 3)) (fun e => (by decide : grp 3 ≠ 1) ((pa 3).mp e.symm))
          (rev rz) (rev pz) (rev pq)
      · exact Op606Pure.path6 G hp (f 3) (f 2) (f 1) q z (f 5)
          (Op606Parity.cy f 3 2 (by decide)) (Op606Parity.cy f 2 1 (by decide)) ((qa 1).mpr (by decide)).symm
          qz (h5).symm (Op606Parity.ncy f 3 1 (by decide))
          (fun e => (by decide : grp 3 ≠ 1) ((qa 3).mp e.symm)) h3 (Op606Parity.ncy f 3 5 (by decide))
          (fun e => (by decide : grp 2 ≠ 1) ((qa 2).mp e.symm)) h2 (Op606Parity.ncy f 2 5 (by decide))
          z1 (Op606Parity.ncy f 1 5 (by decide)) (rev (fun e => (by decide : grp 5 ≠ 1) ((qa 5).mp e.symm)))
  · by_cases h0 : G.Adj (f 0) z
    · exact Op606Pure.path6 G hp (f 5) (f 0) z q r p
        (Op606Parity.cy f 5 0 (by decide)) h0 (qz).symm
        (rq).symm rp h5
        (fun e => (by decide : grp 5 ≠ 1) ((qa 5).mp e.symm)) (rev (far 5)) (fun e => (by decide : grp 5 ≠ 1) ((pa 5).mp e.symm))
        (fun e => (by decide : grp 0 ≠ 1) ((qa 0).mp e.symm)) (rev (far 0)) (fun e => (by decide : grp 0 ≠ 1) ((pa 0).mp e.symm))
        (rev rz) (rev pz) (rev pq)
    · by_cases h8 : G.Adj u z
      · exact Op606Pure.path6 G hp (f 0) (f 1) p r u z
          (Op606Parity.cy f 0 1 (by decide)) ((pa 1).mpr (by decide)).symm (rp).symm
          ru h8 (fun e => (by decide : grp 0 ≠ 1) ((pa 0).mp e.symm))
          (rev (far 0)) (fun e => (by decide : grp 0 ≠ 2) ((ua 0).mp e.symm)) h0
          (rev (far 1)) (fun e => (by decide : grp 1 ≠ 2) ((ua 1).mp e.symm)) z1
          pu pz rz
      · exact Op606Pure.path6 G hp (f 0) (f 5) u r q z
          (Op606Parity.cy f 0 5 (by decide)) ((ua 5).mpr (by decide)).symm (ru).symm
          rq qz (fun e => (by decide : grp 0 ≠ 2) ((ua 0).mp e.symm))
          (rev (far 0)) (fun e => (by decide : grp 0 ≠ 1) ((qa 0).mp e.symm)) h0
          (rev (far 5)) (fun e => (by decide : grp 5 ≠ 1) ((qa 5).mp e.symm)) h5
          uq h8 rz

theorem finish2 {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    {r p u q z : V} (far : ∀ i, ¬G.Adj r (f i)) (pa : signature f 2 p) (ua : signature f 1 u)
    (qa : signature f 2 q) (rp : G.Adj r p) (ru : G.Adj r u) (rq : G.Adj r q)
    (pu : ¬G.Adj p u) (pq : ¬G.Adj p q) (uq : ¬G.Adj u q) (qz : G.Adj q z) :
    G.Adj (f 5) z ∨ G.Adj r z ∨ G.Adj p z := by
  by_contra! miss
  obtain ⟨z1,rz,pz⟩ := miss
  have rev {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm
  by_cases h5 : G.Adj (f 1) z
  · by_cases h2 : G.Adj (f 4) z
    · exact Op606Pure.path6 G hp (f 1) z (f 4) (f 5) p r
        h5 (h2).symm (Op606Parity.cy f 4 5 (by decide))
        ((pa 5).mpr (by decide)).symm (rp).symm (Op606Parity.ncy f 1 4 (by decide))
        (Op606Parity.ncy f 1 5 (by decide)) (fun e => (by decide : grp 1 ≠ 2) ((pa 1).mp e.symm)) (rev (far 1))
        (rev z1) (rev pz) (rev rz)
        (fun e => (by decide : grp 4 ≠ 2) ((pa 4).mp e.symm)) (rev (far 4)) (rev (far 5))
    · by_cases h3 : G.Adj (f 3) z
      · exact Op606Pure.path6 G hp (f 4) (f 3) z q r p
          (Op606Parity.cy f 4 3 (by decide)) h3 (qz).symm
          (rq).symm rp h2
          (fun e => (by decide : grp 4 ≠ 2) ((qa 4).mp e.symm)) (rev (far 4)) (fun e => (by decide : grp 4 ≠ 2) ((pa 4).mp e.symm))
          (fun e => (by decide : grp 3 ≠ 2) ((qa 3).mp e.symm)) (rev (far 3)) (fun e => (by decide : grp 3 ≠ 2) ((pa 3).mp e.symm))
          (rev rz) (rev pz) (rev pq)
      · exact Op606Pure.path6 G hp (f 3) (f 4) (f 5) q z (f 1)
          (Op606Parity.cy f 3 4 (by decide)) (Op606Parity.cy f 4 5 (by decide)) ((qa 5).mpr (by decide)).symm
          qz (h5).symm (Op606Parity.ncy f 3 5 (by decide))
          (fun e => (by decide : grp 3 ≠ 2) ((qa 3).mp e.symm)) h3 (Op606Parity.ncy f 3 1 (by decide))
          (fun e => (by decide : grp 4 ≠ 2) ((qa 4).mp e.symm)) h2 (Op606Parity.ncy f 4 1 (by decide))
          z1 (Op606Parity.ncy f 5 1 (by decide)) (rev (fun e => (by decide : grp 1 ≠ 2) ((qa 1).mp e.symm)))
  · by_cases h0 : G.Adj (f 0) z
    · exact Op606Pure.path6 G hp (f 1) (f 0) z q r p
        (Op606Parity.cy f 1 0 (by decide)) h0 (qz).symm
        (rq).symm rp h5
        (fun e => (by decide : grp 1 ≠ 2) ((qa 1).mp e.symm)) (rev (far 1)) (fun e => (by decide : grp 1 ≠ 2) ((pa 1).mp e.symm))
        (fun e => (by decide : grp 0 ≠ 2) ((qa 0).mp e.symm)) (rev (far 0)) (fun e => (by decide : grp 0 ≠ 2) ((pa 0).mp e.symm))
        (rev rz) (rev pz) (rev pq)
    · by_cases h8 : G.Adj u z
      · exact Op606Pure.path6 G hp (f 0) (f 5) p r u z
          (Op606Parity.cy f 0 5 (by decide)) ((pa 5).mpr (by decide)).symm (rp).symm
          ru h8 (fun e => (by decide : grp 0 ≠ 2) ((pa 0).mp e.symm))
          (rev (far 0)) (fun e => (by decide : grp 0 ≠ 1) ((ua 0).mp e.symm)) h0
          (rev (far 5)) (fun e => (by decide : grp 5 ≠ 1) ((ua 5).mp e.symm)) z1
          pu pz rz
      · exact Op606Pure.path6 G hp (f 0) (f 1) u r q z
          (Op606Parity.cy f 0 1 (by decide)) ((ua 1).mpr (by decide)).symm (ru).symm
          rq qz (fun e => (by decide : grp 0 ≠ 1) ((ua 0).mp e.symm))
          (rev (far 0)) (fun e => (by decide : grp 0 ≠ 2) ((qa 0).mp e.symm)) h0
          (rev (far 1)) (fun e => (by decide : grp 1 ≠ 2) ((qa 1).mp e.symm)) h5
          uq h8 rz

end Op606Anchor

theorem pk_free_six_hole_singleton_deep_robber_of_site_meeting_nonantipodal_exits {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (types : ∀ z, G.Adj r z → ¬G.Adj z (f 0) →
      Op606Pure.signature f 1 z ∨ Op606Pure.signature f 2 z) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  have single (z) (rz : G.Adj r z) : ∃ i, G.Adj z (f i) := by
    by_cases h : G.Adj z (f 0)
    · exact ⟨0,h⟩
    rcases types z rz h with sig|sig
    · exact ⟨1,(sig 1).mpr (by decide)⟩
    · exact ⟨2,(sig 2).mpr (by decide)⟩
  by_contra lose
  have rotated := Op606GateCount.turn_loses G (by decide) hp f r far single lose (2:Fin 6)
  have get (b : Fin 6) (bb : b=1 ∨ b=2) : ∃ p, G.Adj r p ∧ Op606Pure.signature f (Op606Pure.grp b) p := by
    obtain ⟨p,_,tight,_,_,_⟩:=Op606GateCount.two G hc (by decide) hp f r far single lose b
    have avoid : ¬G.Adj p (f 0) := by
      intro e
      have eq : (0-b)+b=0 := sub_add_cancel _ _
      have h:=tight.2.2.2 (0-b) (by simpa only [eq] using e)
      rcases bb with h'|h'
      · subst b; exact (by decide : ¬(0-1 : Fin 6).val ≤ 3) h
      · subst b; exact (by decide : ¬(0-2 : Fin 6).val ≤ 3) h
    rcases types p tight.1 avoid with sig|sig
    · exact ⟨p,tight.1,((sig b).mp tight.2.1).symm ▸ sig⟩
    · exact ⟨p,tight.1,((sig b).mp tight.2.1).symm ▸ sig⟩
  let C (p u : V) : Fin 3 → V := ![u,f 0,p]
  have legal (p u) (pa : Op606Pure.signature f 1 p) (ua : Op606Pure.signature f 2 u) (i : Fin 3) :
      C p u i=Op606Rotation.block (Op606Rotation.turn f 2) i ∨
      G.Adj (Op606Rotation.block (Op606Rotation.turn f 2) i) (C p u i) := by
    fin_cases i
    · exact .inr ((ua 5).mpr (by decide)).symm
    · exact .inl rfl
    · exact .inr ((pa 1).mpr (by decide)).symm
  have pair : ∃ p u, G.Adj r p ∧ G.Adj r u ∧ Op606Pure.signature f 1 p ∧ Op606Pure.signature f 2 u ∧ ¬G.Adj p u := by
    obtain ⟨p,rp,pa⟩:=get 1 (.inl rfl)
    obtain ⟨u,ru,ua⟩:=get 2 (.inr rfl)
    have esc : ∃ q, (q=r ∨ G.Adj r q) ∧ ¬Op606Train.covered G (C p u) q := by
      by_contra! h
      exact rotated (.step _ _ (C p u) (legal p u pa ua) (fun q mv => Op606Rotation.covered_win (h q mv)))
    obtain ⟨q,mq,safe⟩ := esc
    have rq:=mq.resolve_left (fun eq => safe ⟨2,.inr (eq ▸ rp.symm)⟩)
    rcases types q rq (fun e => safe ⟨1,.inr e.symm⟩) with qa|qa
    · exact ⟨q,u,rq,ru,qa,ua,fun e => safe ⟨0,.inr e.symm⟩⟩
    · exact ⟨p,q,rp,rq,pa,qa,fun e => safe ⟨2,.inr e⟩⟩
  obtain ⟨p,u,rp,ru,pa,ua,pu⟩:=pair
  apply rotated
  apply CopsCanWinFrom.step _ _ (C p u) (legal p u pa ua)
  intro q mq
  by_cases safe : Op606Train.covered G (C p u) q
  · exact Op606Rotation.covered_win safe
  have rq:=mq.resolve_left (fun eq => safe ⟨2,.inr (eq ▸ rp.symm)⟩)
  have pq : ¬G.Adj p q := fun e => safe ⟨2,.inr e⟩
  have uq : ¬G.Adj u q := fun e => safe ⟨0,.inr e⟩
  rcases types q rq (fun e => safe ⟨1,.inr e.symm⟩) with qa|qa
  · let D : Fin 3 → V := ![r,f 1,p]
    apply CopsCanWinFrom.step _ _ D
    · intro i; fin_cases i
      · exact .inr ru.symm
      · exact .inr (Op606Parity.cy f 0 1 (by decide))
      · exact .inl rfl
    intro z mv; apply Op606Rotation.covered_win
    rcases mv with eq|e
    · exact ⟨0,.inr (eq ▸ rq)⟩
    rcases Op606Anchor.finish1 G hp f (fun i => (far i).2) pa ua qa rp ru rq pu pq uq e with h|h|h
    · exact ⟨1,.inr h⟩
    · exact ⟨0,.inr h⟩
    · exact ⟨2,.inr h⟩
  · let D : Fin 3 → V := ![u,f 5,r]
    apply CopsCanWinFrom.step _ _ D
    · intro i; fin_cases i
      · exact .inl rfl
      · exact .inr (Op606Parity.cy f 0 5 (by decide))
      · exact .inr rp.symm
    intro z mv; apply Op606Rotation.covered_win
    rcases mv with eq|e
    · exact ⟨2,.inr (eq ▸ rq)⟩
    rcases Op606Anchor.finish2 G hp f (fun i => (far i).2) ua pa qa ru rp rq (fun h => pu h.symm) uq pq e with h|h|h
    · exact ⟨1,.inr h⟩
    · exact ⟨2,.inr h⟩
    · exact ⟨0,.inr h⟩
