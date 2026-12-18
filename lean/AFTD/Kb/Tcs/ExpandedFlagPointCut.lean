import AFTD.Prelude
import AFTD.Kb.Tcs.ExpandedDesignFlagGraph
import AFTD.Kb.Tcs.SymmetricDesign

/-!
# expanded_flag_point_cut

Topic: graphs   Node: 57ac2c5887e3

Provenance: helper lemma. Helper for OP-3580, vertex connectivity in arXiv:2612.17499 Section 6.5, Problem 4.

For a finite symmetric design D with at least two points and a positive expansion size K, some set T of exactly k vertices disconnects the expanded graph, in the sense that the induced graph on the complement is not preconnected.
-/

theorem expanded_flag_point_cut {P B : Type*} [Fintype P] [Fintype B] {k K : ℕ}
    (D : SymmetricDesign P B k) [Nontrivial P] (hK : 1 ≤ K) :
    ∃ T : Finset ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2}), T.card = k ∧
      ¬ ((expanded_design_flag_graph D K).induce (Tᶜ : Set ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2}))).Preconnected := by
  classical
  let _ : DecidableRel D.inc := D.decInc
  let V := ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2})
  obtain ⟨p,q,hpq⟩ := exists_pair_ne P
  let f : {b : B // D.inc p b} ↪ V :=
    ⟨fun b => .inr ⟨(p, b.val), b.property⟩, by
      intro b c h
      exact Subtype.ext (congrArg (fun z : {z : P × B // D.inc z.1 z.2} =>
        z.val.2) (Sum.inr.inj h))⟩
  let T : Finset V := Finset.univ.map f
  refine ⟨T, ?_, ?_⟩
  · rw [show T = Finset.univ.map f from rfl, Finset.card_map, Finset.card_univ]
    exact D.point_deg p
  let W := (Tᶜ : Set V)
  let H := (expanded_design_flag_graph D K).induce W
  let i : Fin K := ⟨0, hK⟩
  have survives (r : P) : (Sum.inl (r,i) : V) ∈ W := by
    intro h
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp h
    cases hb
  let u : W := ⟨.inl (p,i), survives p⟩
  let v : W := ⟨.inl (q,i), survives q⟩
  let inside (x : W) : Prop := ∃ j : Fin K, x.val = .inl (p,j)
  have step (x y : W) (a : H.Adj x y) (h : inside x) : inside y := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨j,hj⟩ := h
    change x = .inl (p,j) at hj
    subst x
    rcases y with ⟨⟨r,l⟩ | ⟨⟨r,b⟩,hr⟩,hy⟩
    · change p = r ∧ j ≠ l at a
      exact ⟨l, by change (Sum.inl (r,l) : V) = .inl (p,l); rw [a.1]⟩
    · change p = r at a
      subst r
      exact (hy (Finset.mem_map.mpr ⟨⟨b,hr⟩, Finset.mem_univ _, rfl⟩)).elim
  have stay (z : W) (h : H.Reachable u z) : inside z := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨i,rfl⟩
    | tail _ a ih => exact step _ _ a ih
  intro h
  obtain ⟨j,hj⟩ := stay v (h u v)
  exact hpq (congrArg Prod.fst (Sum.inl.inj hj)).symm
