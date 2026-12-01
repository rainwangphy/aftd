import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# pk_free_six_hole_singleton_deep_robber_degree_at_most_six

Topic: graphs   Node: 74b6a82aed2a

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

From three consecutive sites of an induced six-cycle in a finite connected graph with no induced six-vertex path, three cops can capture a robber of degree at most six whose component outside the closed neighborhood of the cycle is a singleton.
-/

namespace Op606Pure

theorem label_eq {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 6 ↪g G} {r z : V}
    {b c : Fin 6} (hb : Op606GateCount.tight f r b z) (hc : Op606GateCount.tight f r c z) : grp b=grp c :=
  facts.1 _ _ (hc.2.2.2 (b-c) (by simpa using hb.2.1)) (hb.2.2.2 (c-b) (by simpa using hc.2.1))

theorem pure {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (deg : G.degree r ≤ 6)
    (supply : ∀ b : Fin 6, ∃ p q, Op606GateCount.tight f r b p ∧ Op606GateCount.tight f r b q ∧ p≠q ∧ ¬G.Adj p q) :
    ∃ X : Fin 3 → Bool → V, (∀ a b, G.Adj r (X a b)) ∧ (∀ z, G.Adj r z → ∃ a b, z=X a b) ∧
      ∀ a b i, G.Adj (X a b) (f i) ↔ grp i=a := by
  classical
  choose p q ps qs pq pn using supply
  let X (a : Fin 3) (b : Bool) := if b then p (base a) else q (base a)
  have atBase (a b) : Op606GateCount.tight f r (base a) (X a b) := by
    cases b <;> first | exact ps _ | exact qs _
  let F (u : Fin 3 × Bool) : G.neighborSet r := ⟨X u.1 u.2,(atBase _ _).1⟩
  have inj : Function.Injective F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have v := congrArg Subtype.val eq
    change X i a=X j b at v
    have same:=label_eq (atBase i a) (v ▸ atBase j b)
    rw [(facts.2.1 i).1,(facts.2.1 j).1] at same
    subst j
    cases a <;> cases b
    · rfl
    · exact (pq _ v.symm).elim
    · exact (pq _ v).elim
    · rfl
  have card := Fintype.card_le_of_injective F inj
  have bij := (Fintype.bijective_iff_injective_and_card F).mpr ⟨inj,by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,SimpleGraph.card_neighborSet_eq_degree] at card ⊢
    omega⟩
  have all (z : V) (rz : G.Adj r z) : ∃ a b,z=X a b := by
    obtain ⟨⟨a,b⟩,h⟩ := bij.surjective ⟨z,rz⟩
    exact ⟨a,b,(congrArg Subtype.val h).symm⟩
  refine ⟨X,fun a b => (atBase a b).1,all,?_⟩
  intro a b i
  let t := (3:Fin 6)+base a
  have whereAt (z : V) (hz : Op606GateCount.tight f r t z) : ∃ d,z=X a d := by
    obtain ⟨g,d,h⟩ := all z hz.1
    have same:=label_eq hz (h ▸ atBase g d)
    rw [(facts.2.1 a).2,(facts.2.1 g).1] at same
    exact ⟨d,same ▸ h⟩
  obtain ⟨c,pc⟩ := whereAt _ (ps t)
  obtain ⟨d,qd⟩ := whereAt _ (qs t)
  have ne : c≠d := fun h => pq t (pc.trans ((congrArg (X a) h).trans qd.symm))
  have tb : Op606GateCount.tight f r t (X a b) := by
    rcases (show b=c ∨ b=d by cases b <;> cases c <;> cases d <;> simp_all) with e|e
    · rw [e,←pc]; exact ps t
    · rw [e,←qd]; exact qs t
  have ab:=atBase a b
  constructor
  · intro h
    exact (facts.2.2.1 a i).1 ⟨ab.2.2.2 _ (by simpa using h),tb.2.2.2 _ (by simpa [t] using h)⟩
  · intro h
    rcases (facts.2.2.1 a i).2 h with e|e
    · exact e ▸ ab.2.1
    · exact e ▸ tb.2.1

end Op606Pure

theorem pk_free_six_hole_singleton_deep_robber_degree_at_most_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (deg : G.degree r ≤ 6) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  by_contra lose
  obtain ⟨X,touch,all,contact⟩ := Op606Pure.pure G f r deg (Op606GateCount.two G hc (by decide) hp f r far single lose)
  apply lose
  apply pk_free_six_hole_singleton_deep_robber_antipodal_exits G hc hp f r far
  intro z h
  obtain ⟨a,b,rfl⟩:=all z h
  exact ⟨a,contact a b⟩
