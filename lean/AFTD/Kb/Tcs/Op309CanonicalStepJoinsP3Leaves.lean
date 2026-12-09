import AFTD.Prelude
import AFTD.Kb.Tcs.Op309SelectedComponentIsP3
import AFTD.Kb.Tcs.Op309CubicLeafTwoOutsideEdges
import AFTD.Kb.Tcs.Op309CubicCentreUniqueOutsideEdge
import AFTD.Kb.Tcs.Op309PaddedAlmostStarPortGraphValid
import AFTD.Kb.Tcs.Op309SelectedEdgeGraph
import AFTD.Kb.Tcs.Op309PaddedBoundaryPort
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op309_canonical_step_joins_p3_leaves

Topic: graphs   Node: 74a979be699b

Provenance: helper lemma. Helper for op309_acyclic_leaf_interaction_acyclic_source (OP-309 almost-star port route).

In a cubic graph whose selected components are P3s (the three degree hypotheses) with a valid padded port map q: if two distinct unselected edges x, y have the same q-class and have endpoints a in x and b in y, a covered, joined in the selected graph (one step of the canonical chain relation), then a and b are the two leaves of one selected P3 (a, c, b).
-/

theorem op309_canonical_step_joins_p3_leaves
    {V A : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (Q : SimpleGraph A) (q : Sum G.edgeSet (V × Fin 3) → A)
    (hcub : ∀ v, (G.neighborSet v).ncard = 3)
    (hd : ∀ v : V, (R.filter fun e => v ∈ e.1).card ≤ 2)
    (hiso : ∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f)
    (h22 : ∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧ (R.filter fun e => a ∈ e.1).card = 2 ∧
      (R.filter fun e => b ∈ e.1).card = 2)
    (hval : op309_padded_almost_star_port_graph_valid G R Q q)
    (x y : G.edgeSet) (hx : x ∉ R) (hy : y ∉ R) (hq : q (.inl x) = q (.inl y)) (hxy : x ≠ y)
    (a b : V) (ha : a ∈ x.1) (hb : b ∈ y.1) (hca : (R.filter fun g => a ∈ g.1).Nonempty)
    (hreach : (op309_selected_edge_graph G R).Reachable a b) :
    ∃ c : V, [a,c,b].Nodup ∧ s(a,c) ∈ R.image Subtype.val ∧ s(c,b) ∈ R.image Subtype.val ∧
      (R.filter fun e => a ∈ e.1).card = 1 ∧ (R.filter fun e => c ∈ e.1).card = 2 ∧
      (R.filter fun e => b ∈ e.1).card = 1 := by
  classical
  obtain ⟨u, v, w, hnd, huv, hvw, hcu, hcv, hcw, hre⟩ :=
    op309_selected_component_is_p3 G R hd hiso h22 a hca
  have ha' := hre a (SimpleGraph.Reachable.refl a)
  have hb' := hre b hreach
  have hP3 := hval.2.1
  obtain ⟨pv, hpv, hvpv, hvuniq⟩ := op309_cubic_centre_unique_outside_edge G R hcub v hcv
  have nuv : u ≠ v := by rintro rfl; simp at hnd
  have nuw : u ≠ w := by rintro rfl; simp at hnd
  have nvw : v ≠ w := by rintro rfl; simp at hnd
  have hnd' : [w,v,u].Nodup := by simp [nuv.symm, nuw.symm, nvw.symm]
  have hwv : s(w,v) ∈ R.image Subtype.val := by rw [Sym2.eq_swap]; exact hvw
  have hvu : s(v,u) ∈ R.image Subtype.val := by rw [Sym2.eq_swap]; exact huv
  -- the clique at a leaf l of the P3 (l, v, l')
  have hleaf : ∀ l l' : V, [l,v,l'].Nodup → s(l,v) ∈ R.image Subtype.val →
      s(v,l') ∈ R.image Subtype.val → (R.filter fun e => l ∈ e.1).card = 1 →
      (R.filter fun e => l' ∈ e.1).card = 1 →
      ∀ e e' : G.edgeSet, e ∉ R → e' ∉ R → l ∈ e.1 → l ∈ e'.1 → e ≠ e' →
        q (.inl pv) ≠ q (.inl e) ∧ q (.inl e) ≠ q (.inl e') := by
    intro l l' hn h1 h2 hl hl' e e' he he' hle hle' hee'
    obtain ⟨c₁, c₂, hc, hc₁, hc₂, hlc₁, hlc₂⟩ :=
      op309_cubic_leaf_two_outside_edges G R hcub l' hl'
    have := (hP3 l v l' hn h1 h2 hl hcv hl' (.inl e) (.inl e') (.inl pv) (.inl c₁) (.inl c₂)
      ⟨he, hle⟩ ⟨he', hle'⟩ (fun h => hee' (Sum.inl.inj h)) ⟨hpv, hvpv⟩
      ⟨hc₁, hlc₁⟩ ⟨hc₂, hlc₂⟩ (fun h => hc (Sum.inl.inj h))).2
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil,
      and_true] at this
    exact ⟨this.1.1.ne, this.2.ne⟩
  have hleaf1 : ∀ l l' : V, [l,v,l'].Nodup → s(l,v) ∈ R.image Subtype.val →
      s(v,l') ∈ R.image Subtype.val → (R.filter fun e => l ∈ e.1).card = 1 →
      (R.filter fun e => l' ∈ e.1).card = 1 →
      ∀ e : G.edgeSet, e ∉ R → l ∈ e.1 → q (.inl pv) ≠ q (.inl e) := by
    intro l l' hn h1 h2 hl hl' e he hle
    obtain ⟨p, p', hpp, hp, hp', hlp, hlp'⟩ := op309_cubic_leaf_two_outside_edges G R hcub l hl
    by_cases hep : e = p
    · exact (hleaf l l' hn h1 h2 hl hl' e p' he hp' hle hlp' (hep ▸ hpp)).1
    · exact (hleaf l l' hn h1 h2 hl hl' e p he hp hle hlp hep).1
  have hxv : a = v → x = pv := fun h => hvuniq x hx (h ▸ ha)
  have hyv : b = v → y = pv := fun h => hvuniq y hy (h ▸ hb)
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact absurd hq (hleaf _ _ hnd huv hvw hcu hcw x y hx hy ha hb hxy).2
  · exact absurd (hyv rfl ▸ hq).symm (hleaf1 _ _ hnd huv hvw hcu hcw x hx ha)
  · exact ⟨v, hnd, huv, hvw, hcu, hcv, hcw⟩
  · exact absurd (hxv rfl ▸ hq) (hleaf1 _ _ hnd huv hvw hcu hcw y hy hb)
  · exact absurd ((hxv rfl).trans (hyv rfl).symm) hxy
  · exact absurd (hxv rfl ▸ hq) (hleaf1 _ _ hnd' hwv hvu hcw hcu y hy hb)
  · exact ⟨v, hnd', hwv, hvu, hcw, hcv, hcu⟩
  · exact absurd (hyv rfl ▸ hq).symm (hleaf1 _ _ hnd' hwv hvu hcw hcu x hx ha)
  · exact absurd hq (hleaf _ _ hnd' hwv hvu hcw hcu x y hx hy ha hb hxy).2
