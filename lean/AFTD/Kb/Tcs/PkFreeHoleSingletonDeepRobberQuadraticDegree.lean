import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDegreeBound
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_singleton_deep_robber_quadratic_degree

Topic: graphs   Node: 696ed122f5a7

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least six in a finite connected graph with no induced k-vertex path, k minus three consecutive cops on an induced k-cycle can capture a singleton far robber whenever three times its degree is smaller than k times k minus three.
-/

namespace Op606Incidence

def privateAt {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (f : SimpleGraph.cycleGraph k ↪g G)
    (r : V) (b : Fin k) (t : Fin (k-3)) (z : V) := G.Adj r z ∧
    ∀ i, G.Adj z (Op606Rotation.block (Op606Rotation.turn f b) i) ↔ i=t

theorem two {V : Type*} (G : SimpleGraph V) (hc : G.Connected) {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) (b : Fin k) (t : Fin (k-3)) :
    ∃ p q, privateAt f r b t p ∧ privateAt f r b t q ∧ p≠q := by
  classical
  let g := Op606Rotation.turn f b
  let C := Op606Rotation.block g
  have lost := Op606GateCount.turn_loses G hk hp f r far single lose b
  have all (z : V) (rz : G.Adj r z) : ∃ i, G.Adj z (C i) := by
    obtain ⟨j,h⟩ := single z rz
    obtain ⟨i,hi⟩ := Op606Rotation.boundary_cover hk hp g (fun j => far (j+b)) rz
      ⟨j-b,by change G.Adj z (f (j-b+b)); simpa using h⟩
    exact ⟨i,hi.symm⟩
  have ex : ∃ p, privateAt f r b t p := by
    by_contra none
    apply lost
    apply Op606Rotation.walk_spare hc C t {r} r _ (fun x hx => .inl (show x=r from hx).symm) r rfl
    intro x hx y xy _
    have ry : G.Adj r y := (show x=r from hx) ▸ xy
    by_contra! no
    have only (i) (h : G.Adj y (C i)) : i=t := by by_contra ne; exact (no i ne).2 h.symm
    obtain ⟨j,aj⟩:=all y ry
    exact none ⟨y,ry,fun i => ⟨only i,fun eq => (show j=i from (only j aj).trans eq.symm) ▸ aj⟩⟩
  obtain ⟨p,pp⟩:=ex
  let D := Function.update C t p
  have here : D t=p := Function.update_self ..
  have leg (i) : D i=C i ∨ G.Adj (C i) (D i) := by
    by_cases eq : i=t
    · subst i; exact .inr (here ▸ ((pp.2 t).mpr rfl).symm)
    · exact .inl (Function.update_of_ne eq _ _)
  have reply : ∃ q, (q=r ∨ G.Adj r q) ∧ ¬Op606Train.covered G D q := by
    by_contra! no
    exact lost (.step _ _ D leg (fun z e => Op606Rotation.covered_win (no z e)))
  obtain ⟨q,mq,safe⟩:=reply
  have rq:=mq.resolve_left (fun eq => safe ⟨t,.inr (by rw [here,eq]; exact pp.1.symm)⟩)
  have only (i) (h : G.Adj q (C i)) : i=t := by
    by_contra ne
    exact safe ⟨i,.inr (by rw [show D i=C i from Function.update_of_ne ne _ _]; exact h.symm)⟩
  obtain ⟨j,aj⟩:=all q rq
  exact ⟨p,q,pp,⟨rq,fun i => ⟨only i,fun eq => (show j=i from (only j aj).trans eq.symm) ▸ aj⟩⟩,
    fun eq => safe ⟨t,.inl (here.trans eq)⟩⟩

theorem two_contacts {V : Type*} (G : SimpleGraph V) {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (z : G.neighborSet r) :
    ∃ i j : Fin k, i≠j ∧ G.Adj z.val (f i) ∧ G.Adj z.val (f j) := by
  obtain ⟨i,hi⟩:=single z.val z.property
  let g:=Op606Rotation.turn f i
  obtain ⟨v,hv,adj⟩:=Op606Private.outside_pair (by omega) hp g z.val
    (fun j eq => (far (j+i)).2 (eq ▸ z.property))
    ⟨0,by change G.Adj z.val (f (0+i)); simpa using hi⟩
  refine ⟨i,v+i,?_,hi,adj⟩
  intro eq
  have vv : v=0 := add_right_cancel (eq.symm.trans (zero_add i).symm)
  simp [vv] at hv

end Op606Incidence

theorem pk_free_hole_singleton_deep_robber_quadratic_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) {k : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (small : 3*G.degree r < k*(k-3)) : CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  classical
  letI : NeZero k := ⟨by omega⟩
  by_contra lose
  choose p q pp qq diff using Op606Incidence.two G hc hk hp f r far single lose
  let I := Fin k × Fin (k-3) × Bool
  let gate (w : I) : G.neighborSet r := if w.2.2 then ⟨p w.1 w.2.1,(pp _ _).1⟩ else ⟨q w.1 w.2.1,(qq _ _).1⟩
  have only (w : I) : Op606Incidence.privateAt f r w.1 w.2.1 (gate w).val := by
    obtain ⟨b,t,x⟩:=w; cases x <;> first | exact pp _ _ | exact qq _ _
  choose left right ne adjL adjR using Op606Incidence.two_contacts G hk hp f r far single
  let anchor (z : G.neighborSet r) (side : Bool) := if side then left z else right z
  have omitted (w : I) : ∃ s : Bool, ((anchor (gate w) s)-w.1).val < 3 := by
    by_contra! none
    have pos (s : Bool) : anchor (gate w) s=⟨w.2.1.val+3,by have:=w.2.1.isLt; omega⟩+w.1 := by
      let u : Fin k := anchor (gate w) s-w.1
      have high : 3 ≤ u.val := none s
      let j : Fin (k-3) := ⟨u.val-3,by have:=u.isLt; omega⟩
      have eq : (⟨j.val+3,by have:=j.isLt; omega⟩ : Fin k)=u := Fin.ext (by dsimp [j]; omega)
      have a : G.Adj (gate w).val (f (anchor (gate w) s)) := by cases s <;> first | exact adjL _ | exact adjR _
      have step : G.Adj (gate w).val (Op606Rotation.block (Op606Rotation.turn f w.1) j) := by
        change G.Adj _ (f (_+w.1)); rw [eq]; simpa [u] using a
      have jt := ((only w).2 j).mp step
      have ueq : u=⟨w.2.1.val+3,by have:=w.2.1.isLt; omega⟩ := by simpa only [jt] using eq.symm
      rw [←ueq]; exact (sub_add_cancel _ _).symm
    exact ne (gate w) ((pos true).trans (pos false).symm)
  choose side smallSide using omitted
  let idx (w : I) : Fin 3 := ⟨(anchor (gate w) (side w)-w.1).val,smallSide w⟩
  let enc (w : I) := (gate w,side w,idx w)
  have inj : Function.Injective enc := by
    intro x y eq
    have g : gate x=gate y := congrArg Prod.fst eq
    have s : side x=side y := congrArg (fun a : G.neighborSet r × Bool × Fin 3 => a.2.1) eq
    have d : idx x=idx y := congrArg (fun a : G.neighborSet r × Bool × Fin 3 => a.2.2) eq
    have dist : anchor (gate x) (side x)-x.1=anchor (gate y) (side y)-y.1 := Fin.ext (congrArg (fun a : Fin 3 => a.val) d)
    rw [g,s] at dist
    have bx : x.1=y.1 := sub_right_inj.mp dist
    have gv := congrArg Subtype.val g
    have yy := (only y).2
    rw [←bx,←gv] at yy
    have tx : x.2.1=y.2.1 := (yy x.2.1).mp (((only x).2 x.2.1).mpr rfl)
    obtain ⟨i,t,a⟩:=x; obtain ⟨j,u,b⟩:=y
    change i=j at bx; change t=u at tx; subst j; subst u
    cases a <;> cases b
    · rfl
    · exact (diff i t gv.symm).elim
    · exact (diff i t gv).elim
    · rfl
  have bound:=Fintype.card_le_of_injective enc inj
  change Fintype.card (Fin k × Fin (k-3) × Bool) ≤ Fintype.card (G.neighborSet r × Bool × Fin 3) at bound
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,SimpleGraph.card_neighborSet_eq_degree] at bound
  rw [←Nat.mul_assoc,Nat.mul_comm (G.degree r) 6] at bound
  omega
