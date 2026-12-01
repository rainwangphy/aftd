import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.PkFreeHoleTightArcHasBothEndpoints
import AFTD.Kb.Tcs.PkFreeHoleDominatingExitTwoTurnCapture
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_singleton_deep_robber_degree_below_twice_length

Topic: graphs   Node: b1df2763ebc1

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

Fix an induced k-cycle in a finite connected graph with no induced k-vertex path, k at least seven. A robber whose component outside the closed neighborhood of the cycle is a singleton can be captured from the consecutive block of k minus three cops if its degree is less than twice k.
-/

namespace Op606GateCount

def tight {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (f : SimpleGraph.cycleGraph k ↪g G)
    (r : V) (b : Fin k) (z : V) := G.Adj r z ∧ G.Adj z (f b) ∧ G.Adj z (f (3+b)) ∧
    ∀ j : Fin k, G.Adj z (f (j+b)) → j.val ≤ 3

theorem turn_loses {V : Type*} (G : SimpleGraph V) {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) (b : Fin k) :
    ¬CopsCanWinFrom G (k-3) (Op606Rotation.block (Op606Rotation.turn f b)) r := by
  intro win; apply lose
  have phase (n : ℕ) (small : n<k) : (Op606Rotation.phase k n).val=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : (1 : Fin k).val=1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1<k)
      rw [Op606Rotation.phase,Fin.val_add,ih (by omega),one,Nat.mod_eq_of_lt (by omega)]
  have pb : Op606Rotation.phase k b.val=b := Fin.ext (phase b.val b.isLt)
  apply Op606Gap.bring hk hp f {r} (fun x hx i => (show x=r from hx) ▸ far i) _ b.val _ r rfl
  · rintro z ⟨_,x,hx,xz⟩; exact single z ((show x=r from hx) ▸ xz)
  · intro x hx; rw [show x=r from hx]; simpa only [Op606Gap.orientation,pb] using win

theorem two {V : Type*} (G : SimpleGraph V) (hc : G.Connected) {k : ℕ} [NeZero k] (hk : 6 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) (b : Fin k) :
    ∃ p q, tight f r b p ∧ tight f r b q ∧ p≠q ∧ ¬G.Adj p q := by
  classical
  let g := Op606Rotation.turn f b
  let U := op606ExposedExits G g {r}
  have lost := turn_loses G hk hp f r far single lose b
  have fr (i : Fin k) : r≠g i ∧ ¬G.Adj r (g i) := far (i+b)
  have touched (z) (rz : G.Adj r z) : ∃ j, G.Adj z (g j) := by
    obtain ⟨j,hj⟩ := single z rz; exact ⟨j-b,by change G.Adj z (f (j-b+b)); simpa using hj⟩
  have member : U.Nonempty := by
    by_contra no
    apply lost
    let i : Fin (k-3) := ⟨0,by omega⟩
    apply Op606Rotation.walk_spare hc (Op606Rotation.block g) i {r} r _ (fun x hx => .inl (show x=r from hx).symm) r rfl
    intro x hx y xy _
    have ry : G.Adj r y := (show x=r from hx) ▸ xy
    by_contra! none
    apply no; refine ⟨y,⟨r,rfl,ry⟩,touched y ry,?_⟩
    intro j hj
    let a : Fin (k-3) := ⟨j.val-3,by have:=j.isLt; omega⟩
    have ai : a≠i := fun eq => by have h:=congrArg Fin.val eq; change j.val-3=0 at h; omega
    have loc : Op606Rotation.block g a=g j := congrArg g (Fin.ext (by change j.val-3+3=j.val; omega))
    exact ⟨fun eq => (none a ai).1 (loc.trans eq.symm),fun e => (none a ai).2 (by rw [loc]; exact e.symm)⟩
  obtain ⟨p,pu⟩ := member
  have other : ∃ q∈U, p≠q ∧ ¬G.Adj p q := by
    by_contra! no
    apply lost
    have conn : (G.induce ({r} : Set V)).Preconnected := by
      intro x y
      have eq : x=y := Subtype.ext ((show x.val=r from x.property).trans (show y.val=r from y.property).symm)
      rw [eq]
    obtain ⟨C,leg,all⟩ := pk_free_hole_dominating_exit_two_turn_capture G hk hp g {r} conn
      (fun x hx i => (show x=r from hx) ▸ fr i)
      (fun x hx z h => .inr (touched z ((show x=r from hx) ▸ h))) p pu
      (fun q hq => by by_cases e : p=q; exact .inl e; exact .inr (no q hq e))
    exact .step _ _ C leg (fun z hz => Op606Rotation.covered_win (all r rfl z hz))
  obtain ⟨q,qu,pq,non⟩ := other
  have cert (z : V) (hz : z∈U) : tight f r b z := by
    obtain ⟨⟨x,hx,xz⟩,hit,miss⟩ := hz
    have rz : G.Adj r z := (show x=r from hx) ▸ xz
    let P : SimpleGraph.pathGraph 2 ↪g G := {
      toFun := ![r,z]
      inj' := by
        have h:=rz.ne; intro i j eq; fin_cases i <;> fin_cases j <;> simp_all
      map_rel_iff' := by
        have h:=rz.symm; intro i j
        change G.Adj (![r,z] i) (![r,z] j) ↔ (SimpleGraph.pathGraph 2).Adj i j
        fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj] }
    have arc (j) (adj : G.Adj z (g j)) : j.val ≤ 3 := by
      by_contra! h; exact (miss j (by omega)).2 adj
    obtain ⟨left,right⟩ := pk_free_hole_tight_arc_has_both_endpoints G (by decide : 0<2) (by omega) hp g P
      (fun i j => by fin_cases i; exact (fr j).1; exact fun eq => (fr j).2 (eq ▸ rz))
      1 (by decide) (fun i j e => by fin_cases i; exact ((fr j).2 e).elim; rfl) hit arc
    have zero : (⟨0,by omega⟩ : Fin k)=0 := rfl
    have three : (⟨3,by omega⟩ : Fin k)=3 := Fin.ext (by change 3=3%k; rw [Nat.mod_eq_of_lt (by omega)])
    change G.Adj z (f (⟨0,_⟩+b)) at left
    change G.Adj z (f (⟨3,_⟩+b)) at right
    exact ⟨rz,by simpa only [zero,zero_add] using left,by simpa only [three] using right,arc⟩
  exact ⟨p,q,cert p pu,cert q qu,pq,non⟩

theorem apart {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 7 ≤ k)
    {f : SimpleGraph.cycleGraph k ↪g G} {r z : V} {b c : Fin k} (hb : tight f r b z) (hc : tight f r c z) : b=c := by
  have l := hb.2.2.2 (c-b) (by simpa using hc.2.1)
  have t := hc.2.2.2 (b-c) (by simpa using hb.2.1)
  have zero : c-b+(b-c)=0 := by abel
  have eq:=congrArg Fin.val zero
  rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)] at eq
  have vz : (c-b).val=0 := by change (c-b).val+(b-c).val=0 at eq; omega
  have ce : c-b=0 := Fin.ext vz
  exact (sub_eq_zero.mp ce).symm

end Op606GateCount

theorem pk_free_hole_singleton_deep_robber_degree_below_twice_length {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) {k : ℕ} (hk : 7 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (deg : G.degree r < 2*k) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  classical
  letI : NeZero k := ⟨by omega⟩
  by_contra lose
  choose p q ps qs pq _ using Op606GateCount.two G hc (by omega) hp f r far single lose
  let X (t : Fin k × Bool) : G.neighborSet r := if t.2 then ⟨p t.1,(ps _).1⟩ else ⟨q t.1,(qs _).1⟩
  have tight (t : Fin k × Bool) : Op606GateCount.tight f r t.1 (X t).val := by
    obtain ⟨i,b⟩:=t; cases b <;> first | exact ps i | exact qs i
  have inj : Function.Injective X := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have val:=congrArg Subtype.val eq
    have ij : i=j := Op606GateCount.apart hk (tight (i,a)) (val ▸ tight (j,b))
    subst j
    cases a <;> cases b
    · rfl
    · exact (pq i val.symm).elim
    · exact (pq i val).elim
    · rfl
  have h := Fintype.card_le_of_injective X inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,SimpleGraph.card_neighborSet_eq_degree] at h
  omega
