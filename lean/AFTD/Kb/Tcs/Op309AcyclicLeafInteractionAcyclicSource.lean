import AFTD.Prelude
import AFTD.Kb.Tcs.Op309CanonicalPaddedPortClasses
import AFTD.Kb.Tcs.Op309CanonicalClassP3LeafChain
import AFTD.Kb.Tcs.Op309SelectedComponentIsP3
import AFTD.Kb.Tcs.Op309CubicOutsideEdgeCount
import AFTD.Kb.Tcs.Op309CubicCentreUniqueOutsideEdge
import AFTD.Kb.Tcs.Op309PaddedAlmostStarPortGraphValid
import AFTD.Kb.Tcs.Op309PaddedBoundaryPort
import AFTD.Kb.Tcs.Op309SelectedEdgeGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.M

/-!
# op309_acyclic_leaf_interaction_acyclic_source

Topic: graphs   Node: 4fee70e17846

Provenance: helper lemma. OP-309 acyclic leaf-link component interaction, experiments 42651, 42654 and 42656.

If the simple leaf-link interaction graph is a forest and no pair of selected P3s has more than one link, then every valid canonical pairing has acyclic source graph.
-/

theorem op309_labelled_forest_bridge_clash
    {V A : Type*} (H : SimpleGraph V) (Hl : A → SimpleGraph V)
    (hH : H.IsAcyclic) (h4 : ∀ X, Hl X ≤ H) (X : A) (P P' : V) (hne : P ≠ P')
    (r1 : (Hl X).Reachable P P') (r2 : (H \ Hl X).Reachable P P') : False := by
  classical
  obtain ⟨w⟩ := r1
  obtain ⟨p, hp⟩ : ∃ p : (Hl X).Walk P P', p.IsPath := ⟨w.toPath.1, w.toPath.2⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ P1 _ h p' =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨-, hPs⟩ := hp
    have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hH) (h4 X h)
    rw [SimpleGraph.isBridge_iff] at hbr
    apply hbr
    have hedge : ∀ e ∈ p'.edges, e ∈ (H.deleteEdges {s(P, P1)}).edgeSet := by
      intro e he
      have h1 : e ∈ (Hl X).edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p' he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
        refine ⟨h4 X h1, fun hab => ?_⟩
        rw [Set.mem_singleton_iff] at hab
        rw [hab] at he
        exact hPs (p'.fst_mem_support_of_mem_edges he)
    have s1 : (H.deleteEdges {s(P, P1)}).Reachable P1 P' :=
      ⟨p'.transfer _ hedge⟩
    have hle : H \ Hl X ≤ H.deleteEdges {s(P, P1)} := by
      intro a b hab
      rw [SimpleGraph.sdiff_adj] at hab
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hab.1, fun hmem => hab.2 ?_⟩
      rw [Set.mem_singleton_iff] at hmem
      have : s(a, b) ∈ (Hl X).edgeSet := by rw [hmem]; exact h
      exact this
    exact (s1.trans (r2.mono hle).symm).symm

theorem op309_labelled_forest_path_system_acyclic
    {V A : Type*} (H : SimpleGraph V) (S : SimpleGraph A) (I : A → V → Prop)
    (Hl : A → SimpleGraph V) (hH : H.IsAcyclic)
    (h1 : ∀ X Y, S.Adj X Y → ∃ P, I X P ∧ I Y P)
    (h2 : ∀ P X Y Z, I X P → I Y P → I Z P → X = Y ∨ X = Z ∨ Y = Z)
    (h3 : ∀ X P P', I X P → I X P' → (Hl X).Reachable P P')
    (h4 : ∀ X, Hl X ≤ H)
    (h5 : ∀ X Y P P', (Hl X).Adj P P' → (Hl Y).Adj P P' → X = Y) : S.IsAcyclic := by
  classical
  have hmono : ∀ Y Z, Y ≠ Z → Hl Y ≤ H \ Hl Z := by
    intro Y Z hYZ a b hab
    rw [SimpleGraph.sdiff_adj]
    exact ⟨h4 Y hab, fun h => hYZ (h5 Y Z a b hab h)⟩
  have M : ∀ {Y Z : A} (p : S.Walk Y Z), p.IsPath → Y ≠ Z → ∀ P, I Y P →
      ∃ P' U, (H \ Hl Z).Reachable P P' ∧ I Z P' ∧ I U P' ∧ U ≠ Z ∧ s(U, Z) ∈ p.edges := by
    intro Y Z p
    induction p with
    | nil => intro _ h; exact absurd rfl h
    | @cons Y Y' Z h p' ih =>
      intro hp hYZ P hP
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      obtain ⟨P1, hYP1, hY'P1⟩ := h1 Y Y' h
      have r : (H \ Hl Z).Reachable P P1 := (h3 Y P P1 hP hYP1).mono (hmono Y Z hYZ)
      by_cases hY' : Y' = Z
      · subst hY'
        exact ⟨P1, Y, r, hY'P1, hYP1, hYZ, by simp⟩
      · obtain ⟨P', U, r', a1, a2, a3, a4⟩ := ih hp.1 hY' P1 hY'P1
        exact ⟨P', U, r.trans r', a1, a2, a3, by simp [a4]⟩
  intro X0 c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ X1 _ h p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, hedge⟩ := hc
    obtain ⟨P0, hX0, hX1⟩ := h1 X0 X1 h
    obtain ⟨P', U, r, a1, a2, a3, a4⟩ := M p hp h.ne' P0 hX1
    have hne : P0 ≠ P' := by
      rintro rfl
      rcases h2 P0 U X0 X1 a2 hX0 hX1 with h' | h' | h'
      · exact a3 h'
      · subst h'; exact hedge (by rwa [Sym2.eq_swap])
      · exact h.ne h'
    exact op309_labelled_forest_bridge_clash H Hl hH h4 X0 P0 P' hne (h3 X0 P0 P' hX0 a1) r

def op309_in1344_leafOf {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (c a : V) : Prop :=
  (R.filter fun e => a ∈ e.1).card = 1 ∧ s(c,a) ∈ R.image Subtype.val

def op309_in1344_linkGraph {V A : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (q : Sum G.edgeSet (V × Fin 3) → A) (X : A) : SimpleGraph V :=
  SimpleGraph.fromRel (fun c c' => ∃ (a b : V) (e : G.edgeSet),
    op309_in1344_leafOf G R c a ∧ op309_in1344_leafOf G R c' b ∧ e.1 = s(a,b) ∧ q (.inl e) = X)

def op309_in1344_onCentre {V A : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (q : Sum G.edgeSet (V × Fin 3) → A) (X : A) (P : V) : Prop :=
  ∃ (a : V) (e : G.edgeSet), op309_in1344_leafOf G R P a ∧ e ∉ R ∧ a ∈ e.1 ∧ q (.inl e) = X

theorem op309_in1344_linkGraph_adj {V A : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (q : Sum G.edgeSet (V × Fin 3) → A) (X : A) (c c' : V) :
    (op309_in1344_linkGraph G R q X).Adj c c' ↔ c ≠ c' ∧ ∃ (a b : V) (e : G.edgeSet),
      op309_in1344_leafOf G R c a ∧ op309_in1344_leafOf G R c' b ∧ e.1 = s(a,b) ∧
        q (.inl e) = X := by
  rw [op309_in1344_linkGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨a, b, e, h1, h2, h3, h4⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, b, a, e, h2, h1, by rw [h3, Sym2.eq_swap], h4⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem op309_in1344_centre_unique {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (c c' a : V)
    (h : op309_in1344_leafOf G R c a) (h' : op309_in1344_leafOf G R c' a) : c = c' := by
  obtain ⟨hc, hm⟩ := h
  obtain ⟨-, hm'⟩ := h'
  rw [Finset.mem_image] at hm hm'
  obtain ⟨e, he, hea⟩ := hm
  obtain ⟨e', he', hea'⟩ := hm'
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hc
  have m1 : e ∈ R.filter (fun e => a ∈ e.1) :=
    Finset.mem_filter.2 ⟨he, by rw [hea]; exact Sym2.mem_mk_right _ _⟩
  have m2 : e' ∈ R.filter (fun e => a ∈ e.1) :=
    Finset.mem_filter.2 ⟨he', by rw [hea']; exact Sym2.mem_mk_right _ _⟩
  rw [hz, Finset.mem_singleton] at m1 m2
  have : s(c,a) = s(c',a) := by rw [← hea, ← hea', m1, m2]
  exact Sym2.congr_left.1 this

theorem op309_in1344_two_leaves_edge {V A : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (q : Sum G.edgeSet (V × Fin 3) → A) (g : G.edgeSet)
    (a a' c c' : V) (ha : a ∈ g.1) (ha' : a' ∈ g.1)
    (hl : op309_in1344_leafOf G R c a) (hl' : op309_in1344_leafOf G R c' a') :
    (op309_in1344_linkGraph G R q (q (.inl g))).Reachable c c' := by
  by_cases hc : c = c'
  · subst hc; exact SimpleGraph.Reachable.refl _
  · have hne : a ≠ a' := by
      rintro rfl; exact hc (op309_in1344_centre_unique G R c c' a hl hl')
    have hg : g.1 = s(a,a') := (Sym2.mem_and_mem_iff hne).1 ⟨ha, ha'⟩
    exact SimpleGraph.Adj.reachable
      ((op309_in1344_linkGraph_adj G R q _ c c').2 ⟨hc, a, a', g, hl, hl', hg, rfl⟩)

theorem op309_in1344_class_reachable
    {V A : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (Q : SimpleGraph A) (q : Sum G.edgeSet (V × Fin 3) → A)
    (hcub : ∀ v, (G.neighborSet v).ncard = 3)
    (hd : ∀ v : V, (R.filter fun e => v ∈ e.1).card ≤ 2)
    (hiso : ∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f)
    (h22 : ∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧ (R.filter fun e => a ∈ e.1).card = 2 ∧
      (R.filter fun e => b ∈ e.1).card = 2)
    (hval : op309_padded_almost_star_port_graph_valid G R Q q)
    (hcan : op309_canonical_padded_port_classes G R q)
    (X : A) (P P' : V) (h : op309_in1344_onCentre G R q X P)
    (h' : op309_in1344_onCentre G R q X P') :
    (op309_in1344_linkGraph G R q X).Reachable P P' := by
  obtain ⟨a, e, hl, he, hae, rfl⟩ := h
  obtain ⟨a', f, hl', hf, haf, hqf⟩ := h'
  have chain := op309_canonical_class_p3_leaf_chain G R Q q hcub hd hiso h22 hval hcan e f he hf
    hqf.symm
  have key : ∀ f : G.edgeSet, Relation.ReflTransGen
      (fun x y : G.edgeSet =>
        x ∉ R ∧ y ∉ R ∧ q (.inl x) = q (.inl y) ∧ x ≠ y ∧
        ∃ a c b : V, a ∈ x.1 ∧ b ∈ y.1 ∧ [a,c,b].Nodup ∧
          s(a,c) ∈ R.image Subtype.val ∧ s(c,b) ∈ R.image Subtype.val ∧
          (R.filter fun e => a ∈ e.1).card = 1 ∧ (R.filter fun e => c ∈ e.1).card = 2 ∧
          (R.filter fun e => b ∈ e.1).card = 1) e f →
      q (.inl f) = q (.inl e) ∧ ∀ a'' P'' : V, a'' ∈ f.1 → op309_in1344_leafOf G R P'' a'' →
        (op309_in1344_linkGraph G R q (q (.inl e))).Reachable P P'' := by
    intro f chain
    induction chain with
    | refl =>
      exact ⟨rfl, fun a'' P'' h1 h2 => op309_in1344_two_leaves_edge G R q e a a'' P P'' hae h1 hl h2⟩
    | @tail x y _ hstep ih =>
      obtain ⟨-, -, hxy, -, a1, c, b1, ha1, hb1, -, s1, s2, d1, -, d3⟩ := hstep
      have hq : q (.inl y) = q (.inl e) := hxy.symm.trans ih.1
      refine ⟨hq, fun a'' P'' h1 h2 => ?_⟩
      have r1 := ih.2 a1 c ha1 ⟨d1, by rw [Sym2.eq_swap]; exact s1⟩
      have r2 := op309_in1344_two_leaves_edge G R q y b1 a'' c P'' hb1 h1 ⟨d3, s2⟩ h2
      rw [hq] at r2
      exact r1.trans r2
  exact (key f chain).2 a' P' haf hl'

theorem op309_in1344_leaf_ports
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (hcub : ∀ v, (G.neighborSet v).ncard = 3) (z : V)
    (hz : (R.filter fun e => z ∈ e.1).card = 1) :
    ∃ p p' : G.edgeSet, p ≠ p' ∧ p ∉ R ∧ p' ∉ R ∧ z ∈ p.1 ∧ z ∈ p'.1 ∧
      ∀ e : G.edgeSet, e ∉ R → z ∈ e.1 → e = p ∨ e = p' := by
  classical
  have h := op309_cubic_outside_edge_count G R hcub z
  have h2 : ((G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val)).card = 2 := by omega
  obtain ⟨s₁, s₂, hne, heq⟩ := Finset.card_eq_two.1 h2
  have m1 : s₁ ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
    rw [heq]; simp
  have m2 : s₂ ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
    rw [heq]; simp
  rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset] at m1 m2
  refine ⟨⟨s₁, m1.1.1⟩, ⟨s₂, m2.1.1⟩, fun h => hne (congrArg Subtype.val h), ?_, ?_,
    m1.1.2, m2.1.2, ?_⟩
  · exact fun h => m1.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
  · exact fun h => m2.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
  · intro e he hze
    have hmem : e.1 ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
      rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset]
      refine ⟨⟨e.2, hze⟩, fun h => ?_⟩
      obtain ⟨g, hg, hgp⟩ := Finset.mem_image.1 h
      exact he (Subtype.ext hgp ▸ hg)
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

theorem op309_in1344_class_set
    {V A : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (Q : SimpleGraph A) (q : Sum G.edgeSet (V × Fin 3) → A)
    (hcub : ∀ v, (G.neighborSet v).ncard = 3)
    (hval : op309_padded_almost_star_port_graph_valid G R Q q)
    (u v w : V) (hnd : [u,v,w].Nodup) (huv : s(u,v) ∈ R.image Subtype.val)
    (hvw : s(v,w) ∈ R.image Subtype.val)
    (hcu : (R.filter fun e => u ∈ e.1).card = 1) (hcv : (R.filter fun e => v ∈ e.1).card = 2)
    (hcw : (R.filter fun e => w ∈ e.1).card = 1) :
    ∃ α β : A, ∀ e : G.edgeSet, e ∉ R → (u ∈ e.1 ∨ w ∈ e.1) →
      q (.inl e) = α ∨ q (.inl e) = β := by
  obtain ⟨p, p', hpp, hp, hp', hup, hup', hpu⟩ := op309_in1344_leaf_ports G R hcub u hcu
  obtain ⟨r, r', hrr, hr, hr', hwr, hwr', hrw⟩ := op309_in1344_leaf_ports G R hcub w hcw
  obtain ⟨pv, hpv, hvpv, -⟩ := op309_cubic_centre_unique_outside_edge G R hcub v hcv
  have key := (hval.2.1 u v w hnd huv hvw hcu hcv hcw (.inl p) (.inl p') (.inl pv) (.inl r)
    (.inl r') ⟨hp, hup⟩ ⟨hp', hup'⟩ (fun h => hpp (Sum.inl.inj h)) ⟨hpv, hvpv⟩
    ⟨hr, hwr⟩ ⟨hr', hwr'⟩ (fun h => hrr (Sum.inl.inj h))).1
  refine ⟨q (.inl p), q (.inl p'), fun e he hmem => ?_⟩
  rcases hmem with h | h
  · rcases hpu e he h with h0 | h0
    · rw [h0]; exact Or.inl rfl
    · rw [h0]; exact Or.inr rfl
  · rcases hrw e he h with h0 | h0
    · rw [h0]
      rcases key with k | k
      · exact Or.inl k.1.symm
      · exact Or.inr k.2.symm
    · rw [h0]
      rcases key with k | k
      · exact Or.inr k.2.symm
      · exact Or.inl k.1.symm

theorem op309_in1344_sel_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R : Finset G.edgeSet) (x y : V) (h : s(x,y) ∈ R.image Subtype.val) :
    (op309_selected_edge_graph G R).Adj x y := by
  rw [op309_selected_edge_graph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨Finset.mem_coe.2 h, ?_⟩
  obtain ⟨g, -, hgp⟩ := Finset.mem_image.1 h
  rintro rfl
  have := G.not_isDiag_of_mem_edgeSet g.2
  rw [hgp] at this
  exact this rfl

theorem op309_in1344_two_classes
    {V A : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (Q : SimpleGraph A) (q : Sum G.edgeSet (V × Fin 3) → A)
    (hcub : ∀ v, (G.neighborSet v).ncard = 3)
    (hd : ∀ v : V, (R.filter fun e => v ∈ e.1).card ≤ 2)
    (hiso : ∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f)
    (h22 : ∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧ (R.filter fun e => a ∈ e.1).card = 2 ∧
      (R.filter fun e => b ∈ e.1).card = 2)
    (hval : op309_padded_almost_star_port_graph_valid G R Q q)
    (P : V) (X Y Z : A) (hX : op309_in1344_onCentre G R q X P)
    (hY : op309_in1344_onCentre G R q Y P) (hZ : op309_in1344_onCentre G R q Z P) :
    X = Y ∨ X = Z ∨ Y = Z := by
  obtain ⟨a, e, hl, he, hae, hqe⟩ := hX
  obtain ⟨a2, e2, hl2, he2, hae2, hqe2⟩ := hY
  obtain ⟨a3, e3, hl3, he3, hae3, hqe3⟩ := hZ
  obtain ⟨u, v, w, hnd, huv, hvw, hcu, hcv, hcw, hre⟩ :=
    op309_selected_component_is_p3 G R hd hiso h22 a
      (Finset.card_pos.1 (by rw [hl.1]; exact Nat.one_pos))
  have hleafuw : ∀ b, op309_in1344_leafOf G R P b → b = u ∨ b = w := by
    intro b hb
    have r : (op309_selected_edge_graph G R).Reachable a b :=
      ((op309_in1344_sel_adj G R P a hl.2).symm.reachable).trans
        (op309_in1344_sel_adj G R P b hb.2).reachable
    rcases hre b r with h | h | h
    · exact Or.inl h
    · have h1 := hb.1
      rw [h] at h1
      omega
    · exact Or.inr h
  obtain ⟨α, β, hcs⟩ := op309_in1344_class_set G R Q q hcub hval u v w hnd huv hvw hcu hcv hcw
  have c1 : q (.inl e) = α ∨ q (.inl e) = β := by
    rcases hleafuw a hl with h | h
    · exact hcs e he (Or.inl (h ▸ hae))
    · exact hcs e he (Or.inr (h ▸ hae))
  have c2 : q (.inl e2) = α ∨ q (.inl e2) = β := by
    rcases hleafuw a2 hl2 with h | h
    · exact hcs e2 he2 (Or.inl (h ▸ hae2))
    · exact hcs e2 he2 (Or.inr (h ▸ hae2))
  have c3 : q (.inl e3) = α ∨ q (.inl e3) = β := by
    rcases hleafuw a3 hl3 with h | h
    · exact hcs e3 he3 (Or.inl (h ▸ hae3))
    · exact hcs e3 he3 (Or.inr (h ▸ hae3))
  rw [hqe] at c1
  rw [hqe2] at c2
  rw [hqe3] at c3
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;>
    simp [h1, h2, h3]

theorem op309_acyclic_leaf_interaction_acyclic_source
    {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (H : SimpleGraph V) (Q S : SimpleGraph A)
    (q : Sum G.edgeSet (V × Fin 3) → A) :
    (∀ v, (G.neighborSet v).ncard = 3) → (4 : ℕ∞) ≤ G.egirth →
    (let d : V → ℕ := fun v => (R.filter fun e => v ∈ e.1).card
    let selected : V → V → Prop := fun a b => s(a,b) ∈ R.image Subtype.val
    (∀ v, d v ≤ 2) ∧
    (∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f) ∧
    (∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧ d a = 2 ∧ d b = 2) ∧
    (∀ c d' : V, H.Adj c d' ↔ c ≠ d' ∧
      ∃ a b : V, d a = 1 ∧ d b = 1 ∧ selected c a ∧ selected d' b ∧ G.Adj a b) ∧
    (∀ c d' a b a' b' : V,
      d a = 1 → d b = 1 → d a' = 1 → d b' = 1 →
      selected c a → selected d' b → selected c a' → selected d' b' →
      G.Adj a b → G.Adj a' b' → s(a,b) = s(a',b')) ∧
    H.IsAcyclic) →
    op309_padded_almost_star_port_graph_valid G R Q q →
    op309_canonical_padded_port_classes G R q →
    (∀ x y : A, S.Adj x y ↔
      ∃ (a b c : V) (ea ea' : Sum G.edgeSet (V × Fin 3)),
        [a,b,c].Nodup ∧ s(a,b) ∈ R.image Subtype.val ∧
        s(b,c) ∈ R.image Subtype.val ∧
        (R.filter fun e => a ∈ e.1).card = 1 ∧
        (R.filter fun e => b ∈ e.1).card = 2 ∧
        (R.filter fun e => c ∈ e.1).card = 1 ∧
        op309_padded_boundary_port G R a ea ∧
        op309_padded_boundary_port G R a ea' ∧ ea ≠ ea' ∧
        q ea = x ∧ q ea' = y) → S.IsAcyclic := by
  intro hcub _ hyp hval hcan hS
  obtain ⟨hd, hiso, h22, hH, hsingle, hacyc⟩ := hyp
  refine op309_labelled_forest_path_system_acyclic H S (op309_in1344_onCentre G R q)
    (op309_in1344_linkGraph G R q) hacyc ?_
    (fun P X Y Z => op309_in1344_two_classes G R Q q hcub hd hiso h22 hval P X Y Z)
    (fun X P P' => op309_in1344_class_reachable G R Q q hcub hd hiso h22 hval hcan X P P')
    ?_ ?_
  · intro X Y hadj
    obtain ⟨a, b, c, ea, ea', -, hab, -, da, -, -, pa, pa', -, rfl, rfl⟩ := (hS X Y).1 hadj
    have hdeg : G.degree a = 3 := by
      rw [← hcub a, Set.ncard_eq_toFinset_card']; rfl
    have hlf : op309_in1344_leafOf G R b a := ⟨da, by rw [Sym2.eq_swap]; exact hab⟩
    have hport : ∀ p : Sum G.edgeSet (V × Fin 3), op309_padded_boundary_port G R a p →
        op309_in1344_onCentre G R q (q p) b := by
      intro p hp
      cases p with
      | inl e =>
        have hp' : e ∉ R ∧ a ∈ e.1 := hp
        exact ⟨a, e, hlf, hp'.1, hp'.2, rfl⟩
      | inr wj =>
        obtain ⟨w, j⟩ := wj
        have hp' : w = a ∧ j.val < 3 - G.degree a := hp
        obtain ⟨-, hj⟩ := hp'
        rw [hdeg] at hj
        omega
    exact ⟨b, hport ea pa, hport ea' pa'⟩
  · intro X c c' h
    obtain ⟨hne, a, b, e, l1, l2, he, -⟩ := (op309_in1344_linkGraph_adj G R q X c c').1 h
    have hadj : G.Adj a b := by
      have := e.2
      rw [he] at this
      exact (SimpleGraph.mem_edgeSet G).1 this
    exact (hH c c').2 ⟨hne, a, b, l1.1, l2.1, l1.2, l2.2, hadj⟩
  · intro X Y P P' h h'
    obtain ⟨-, a, b, e, l1, l2, he, rfl⟩ := (op309_in1344_linkGraph_adj G R q _ P P').1 h
    obtain ⟨-, a', b', e', l1', l2', he', rfl⟩ := (op309_in1344_linkGraph_adj G R q _ P P').1 h'
    have hadj : G.Adj a b := by
      have := e.2
      rw [he] at this
      exact (SimpleGraph.mem_edgeSet G).1 this
    have hadj' : G.Adj a' b' := by
      have := e'.2
      rw [he'] at this
      exact (SimpleGraph.mem_edgeSet G).1 this
    have hs := hsingle P P' a b a' b' l1.1 l2.1 l1'.1 l2'.1 l1.2 l2.2 l1'.2 l2'.2 hadj hadj'
    have hee : e = e' := Subtype.ext (by rw [he, he', hs])
    rw [hee]
