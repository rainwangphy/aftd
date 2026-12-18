import AFTD.Prelude
import AFTD.Kb.Tcs.ExpandedDesignFlagGraph
import AFTD.Kb.Tcs.SymmetricDesign
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# expanded_flag_delete_lt

Topic: graphs   Node: 3b65e369ff08

Provenance: helper lemma. Helper for OP-3580, vertex connectivity in arXiv:2612.17499 Section 6.5, Problem 4.

For a finite symmetric design D and a positive expansion size K, deleting any set T of fewer than k vertices from the expanded flag graph leaves a preconnected induced graph.
-/

theorem expanded_flag_delete_lt {P B : Type*} [Fintype P] [Fintype B] {k K : ℕ}
    (D : SymmetricDesign P B k) (hK : 1 ≤ K)
    (T : Finset ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2})) (hT : T.card < k) :
    ((expanded_design_flag_graph D K).induce (Tᶜ : Set ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2}))).Preconnected := by
  classical
  let _ : DecidableRel D.inc := D.decInc
  let V := ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2})
  let W := (Tᶜ : Set V)
  let H := (expanded_design_flag_graph D K).induce W
  let pt : V → P := Sum.elim Prod.fst (fun z => z.val.1)
  let bad := T.image pt
  have hbad : bad.card < k := lt_of_le_of_lt Finset.card_image_le hT
  have clean (b : B) : ∃ p : P, D.inc p b ∧ p ∉ bad := by
    by_contra! h
    let f : {p : P // D.inc p b} → ↥bad := fun p => ⟨p.val, h p.val p.property⟩
    have hf : Function.Injective f := fun _ _ e =>
      Subtype.ext (congrArg (fun z : ↥bad => z.val) e)
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hc
    exact hbad.not_ge (le_trans (D.block_size b).ge hc)
  have alive (v : V) (hv : pt v ∉ bad) : v ∈ W :=
    fun hd => hv (Finset.mem_image_of_mem pt hd)
  let i : Fin K := ⟨0, hK⟩
  let copy (p : P) (hp : p ∉ bad) : W := ⟨.inl (p,i), alive _ hp⟩
  let flag (p : P) (b : B) (h : D.inc p b) (hp : p ∉ bad) : W :=
    ⟨.inr ⟨(p,b),h⟩, alive _ hp⟩
  have together (p q : P) (hp : p ∉ bad) (hq : q ∉ bad) :
      H.Reachable (copy p hp) (copy q hq) := by
    by_cases he : p = q
    · subst q
      exact .rfl
    obtain ⟨b,⟨e,d⟩,_⟩ := D.unique_block p q he
    have a : H.Adj (copy p hp) (flag p b e hp) := rfl
    have c : H.Adj (flag p b e hp) (flag q b d hq) := ⟨rfl,he⟩
    have z : H.Adj (flag q b d hq) (copy q hq) := rfl
    exact a.reachable.trans (c.reachable.trans z.reachable)
  have fromFlag (p : P) (b : B) (e : D.inc p b)
      (ha : (Sum.inr ⟨(p,b),e⟩ : V) ∈ W) :
      ∃ (q : P) (hq : q ∉ bad), H.Reachable ⟨.inr ⟨(p,b),e⟩,ha⟩ (copy q hq) := by
    obtain ⟨q,d,hq⟩ := clean b
    refine ⟨q,hq, ?_⟩
    by_cases he : p = q
    · subst q
      exact SimpleGraph.Adj.reachable rfl
    · have a : H.Adj ⟨.inr ⟨(p,b),e⟩,ha⟩ (flag q b d hq) := ⟨rfl,he⟩
      exact a.reachable.trans (SimpleGraph.Adj.reachable rfl)
  have attach (x : W) : ∃ (q : P) (hq : q ∉ bad), H.Reachable x (copy q hq) := by
    rcases x with ⟨⟨p,j⟩ | ⟨⟨p,b⟩,e⟩,hx⟩
    · have liveFlag : ∃ (b : B) (e : D.inc p b), (Sum.inr ⟨(p,b),e⟩ : V) ∈ W := by
        by_contra h
        have dead (b : B) (e : D.inc p b) : (Sum.inr ⟨(p,b),e⟩ : V) ∈ T :=
          Classical.byContradiction fun hh => h ⟨b, e, hh⟩
        let f : {b : B // D.inc p b} → ↥T := fun b =>
          ⟨.inr ⟨(p,b.val),b.property⟩, dead b.val b.property⟩
        have hf : Function.Injective f := by
          intro b c e
          have eq : (f b).val = (f c).val := congrArg Subtype.val e
          exact Subtype.ext (congrArg (fun z : {z : P × B // D.inc z.1 z.2} =>
            z.val.2) (Sum.inr.inj eq))
        have hc := Fintype.card_le_of_injective f hf
        rw [Fintype.card_coe] at hc
        exact hT.not_ge (le_trans (D.point_deg p).ge hc)
      obtain ⟨b,e,ha⟩ := liveFlag
      obtain ⟨q,hq,r⟩ := fromFlag p b e ha
      have a : H.Adj ⟨.inl (p,j),hx⟩ ⟨.inr ⟨(p,b),e⟩,ha⟩ := rfl
      exact ⟨q,hq,a.reachable.trans r⟩
    · exact fromFlag p b e hx
  intro x y
  obtain ⟨p,hp,a⟩ := attach x
  obtain ⟨q,hq,b⟩ := attach y
  exact a.trans ((together p q hp hq).trans b.symm)
