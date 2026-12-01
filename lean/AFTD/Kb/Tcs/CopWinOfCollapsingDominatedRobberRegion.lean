import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F

/-!
# cop_win_of_collapsing_dominated_robber_region

Topic: graphs   Node: 1484dacf6a57

Provenance: helper lemma. OP-606. General form of the shadow argument in the proof of Theorem 1.1, claim (3), arXiv:2301.13175.

Suppose a region can be collapsed to an outside vertex that covers every exit and another allowable vertex dominates the entire region. Deleting the region preserves connectedness. A winning strategy with at least two cops on the remaining induced graph lifts to a winning strategy on the whole graph.
-/

namespace Op606Shadow

def fold {V : Type*} (D : Set V) [DecidablePred (·∈D)] (v : V) (nv : v∉D) (x : V) : ↥(Dᶜ) :=
  if h : x∈D then ⟨v,nv⟩ else ⟨x,h⟩

theorem result {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (D : Set V) (v : V) (nv : v∉D)
    (border : ∀ x∈D, ∀ z, G.Adj x z → z∉D → Op606Region.covers G v z) {c : ℕ}
    (finish : ∀ (C : Fin c → V) (r : V), r∈D → (∃ i, C i=v) → CopsCanWinFrom G c C r) :
    (G.induce Dᶜ).Connected ∧ (HasCopWinStrategy (G.induce Dᶜ) c → HasCopWinStrategy G c) := by
  classical
  let H := G.induce Dᶜ
  let F := fold D v nv
  have inside (x) (hx : x∈D) : (F x).val=v := by simp [F,fold,hx]
  have outside (x) (hx : x∉D) : (F x).val=x := by simp [F,fold,hx]
  have emove (x y : V) (e : G.Adj x y) : F y=F x ∨ H.Adj (F x) (F y) := by
    by_cases xd : x∈D <;> by_cases yd : y∈D
    · exact .inl (Subtype.ext ((inside y yd).trans (inside x xd).symm))
    · rcases border x xd y e yd with eq|adj
      · exact .inl (Subtype.ext ((outside y yd).trans (eq.symm.trans (inside x xd).symm)))
      · exact .inr (show G.Adj (F x).val (F y).val by rwa [inside x xd,outside y yd])
    · rcases border y yd x e.symm xd with eq|adj
      · exact .inl (Subtype.ext ((inside y yd).trans (eq.trans (outside x xd).symm)))
      · exact .inr (show G.Adj (F x).val (F y).val by rw [outside x xd,inside y yd]; exact adj.symm)
    · exact .inr (show G.Adj (F x).val (F y).val by rwa [outside x xd,outside y yd])
  have walk {x y : V} (p : G.Walk x y) : H.Reachable (F x) (F y) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons e _ ih =>
      rcases emove _ _ e with eq|ha
      · exact eq ▸ ih
      · exact ha.reachable.trans ih
  have fixed (x : ↥(Dᶜ)) : F x.val=x := Subtype.ext (outside x.val x.property)
  have pre (x y : ↥(Dᶜ)) : H.Reachable x y := by simpa only [fixed] using walk (hc x.val y.val).some
  refine ⟨{preconnected := pre, nonempty := ⟨⟨v,nv⟩⟩},?_⟩
  rintro ⟨C,start⟩
  let lift (A : Fin c → ↥(Dᶜ)) (i) := (A i).val
  have legal (A B : Fin c → ↥(Dᶜ)) (h : ∀ i, B i=A i ∨ H.Adj (A i) (B i)) (i) :
      lift B i=lift A i ∨ G.Adj (lift A i) (lift B i) := (h i).imp_left (congrArg Subtype.val)
  have play {A q} (h : CopsCanWinFrom H c A q) : ∀ r : V, F r=q → CopsCanWinFrom G c (lift A) r := by
    induction h with
    | capture A q cap =>
      rintro r rfl
      obtain ⟨i,hi⟩ := cap
      by_cases rd : r∈D
      · exact finish _ _ rd ⟨i,(congrArg Subtype.val hi).trans (inside r rd)⟩
      · exact .capture _ _ ⟨i,(congrArg Subtype.val hi).trans (outside r rd)⟩
    | step_capture A q B moves cap =>
      rintro r rfl
      obtain ⟨i,hi⟩ := cap
      by_cases rd : r∈D
      · have pos : lift B i=v := (congrArg Subtype.val hi).trans (inside r rd)
        apply CopsCanWinFrom.step _ _ (lift B) (legal A B moves)
        intro z mv
        by_cases zd : z∈D
        · exact finish _ _ zd ⟨i,pos⟩
        · exact Op606Rotation.covered_win ⟨i,pos ▸ border r rd z (mv.resolve_left (fun eq => zd (eq ▸ rd))) zd⟩
      · exact .step_capture _ _ (lift B) (legal A B moves) ⟨i,(congrArg Subtype.val hi).trans (outside r rd)⟩
    | step A q B moves _ ih =>
      rintro r rfl
      apply CopsCanWinFrom.step _ _ (lift B) (legal A B moves)
      intro z mv
      apply ih (F z) _ z rfl
      exact mv.elim (fun e => .inl (congrArg F e)) (emove r z)
  exact ⟨lift C,fun r => play (start (F r)) r rfl⟩

end Op606Shadow

theorem cop_win_of_collapsing_dominated_robber_region {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {c : ℕ} (hcops : 2≤c) (D : Set V) (v : V) (nv : v∉D)
    (border : ∀ x∈D, ∀ z, G.Adj x z → z∉D → Op606Region.covers G v z)
    (dom : ∃ a, ∀ r∈D, Op606Region.covers G a r) :
    (G.induce Dᶜ).Connected ∧ (HasCopWinStrategy (G.induce Dᶜ) c → HasCopWinStrategy G c) := by
  obtain ⟨a,ha⟩ := dom
  apply Op606Shadow.result G hc D v nv border
  rintro C r hr ⟨i,hi⟩
  let zero : Fin c := ⟨0,by omega⟩
  let one : Fin c := ⟨1,by omega⟩
  have diff : one≠zero := fun eq => by have h:=congrArg Fin.val eq; change 1=0 at h; omega
  obtain ⟨j,hj⟩ : ∃ j : Fin c, j≠i := by
    by_cases h : i=zero
    · exact ⟨one,h ▸ diff⟩
    · exact ⟨zero,Ne.symm h⟩
  exact Op606Rotation.walk_spare hc C j D a
    (fun x hx z e nz => ⟨i,hj.symm,hi ▸ border x hx z e nz⟩) ha r hr
