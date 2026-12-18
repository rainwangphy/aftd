import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasCoherent2Coloring
import AFTD.Kb.Tcs.GraphPartitionableIntoTwoSpanningTrees
import AFTD.Kb.Tcs.Support

/-!
# op_3926_coherent_2_coloring_self

Topic: combinatorics   Node: 0c2c1e30897b

Provenance: original. Related work: arXiv:2612.26857, Section 7, Open Question 4

Let G be a finite simple graph and s a vertex of G. If G - s can be partitioned into two spanning trees, then G admits a coherent 2-coloring with respect to the incidence set of s with itself.
-/

set_option autoImplicit false in
lemma op_3926_coherent_2_coloring_self_isAcyclic_image
    {V : Type*} {S : Set V} {T : Set (Sym2 S)}
    (d : S) (hT : (SimpleGraph.fromEdgeSet T).IsAcyclic) :
    (SimpleGraph.fromEdgeSet ((Sym2.map (Subtype.val : S → V)) '' T)).IsAcyclic := by
  classical
  intro v p hp
  let L : SimpleGraph V := SimpleGraph.fromEdgeSet ((Sym2.map (Subtype.val : S → V)) '' T)
  let K : SimpleGraph S := SimpleGraph.fromEdgeSet T
  have adj_mem : ∀ {x y : V}, L.Adj x y → x ∈ S ∧ y ∈ S := by
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    obtain ⟨hmem, hne⟩ := hxy
    rw [Set.mem_image] at hmem
    obtain ⟨q, hqT, hqmap⟩ := hmem
    constructor
    · have : x ∈ Sym2.map (Subtype.val : S → V) q := by
        rw [hqmap]; simp
      rw [Sym2.mem_map] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact a.property
    · have : y ∈ Sym2.map (Subtype.val : S → V) q := by
        rw [hqmap]; simp
      rw [Sym2.mem_map] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact a.property
  have support_subset : ∀ {u w : V} (q : L.Walk u w), u ∈ S → ∀ x ∈ q.support, x ∈ S := by
    intro u w q
    induction q with
    | nil =>
      intro hu x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst x
      exact hu
    | @cons u v w huv q ih =>
      intro hu x hx
      rw [SimpleGraph.Walk.support_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact ih (adj_mem huv).2 x hx'
  have hvS : v ∈ S := by
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons h _ => exact (adj_mem h).1
  have hsuppS : ∀ x ∈ p.support, x ∈ S := support_subset p hvS
  let g : V → S := fun x => if hx : x ∈ S then ⟨x, hx⟩ else d
  have hg_val_of_mem : ∀ {x : V}, (hx : x ∈ S) → (g x : V) = x := by
    intro x hx
    simp [g, hx]
  have hg_inj_on_S : ∀ {x y : V}, x ∈ S → y ∈ S → g x = g y → x = y := by
    intro x y hx hy hxy
    have := congrArg Subtype.val hxy
    simpa [hg_val_of_mem hx, hg_val_of_mem hy] using this
  have hg_inj_supp : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → g x = g y → x = y := by
    intro x y hx hy hxy
    exact hg_inj_on_S (hsuppS x hx) (hsuppS y hy) hxy
  let φ : L →g K := {
    toFun := g
    map_rel' := by
      intro x y hxy
      have hxS : x ∈ S := (adj_mem hxy).1
      have hyS : y ∈ S := (adj_mem hxy).2
      rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
      obtain ⟨hmem, hne⟩ := hxy
      rw [Set.mem_image] at hmem
      obtain ⟨q, hqT, hqmap⟩ := hmem
      constructor
      · have hpair : Sym2.map (Subtype.val : S → V) s(g x, g y) = s(x, y) := by
          simp [Sym2.map_mk, g, hxS, hyS]
        have hq' : Sym2.map (Subtype.val : S → V) q = Sym2.map (Subtype.val : S → V) s(g x, g y) := by
          rw [hqmap, hpair]
        have heq : q = s(g x, g y) := Sym2.map.injective Subtype.val_injective hq'
        rw [← heq]
        exact hqT
      · intro hEq
        exact hne (hg_inj_on_S hxS hyS hEq)
  }
  have heq_of_map_edge : ∀ {e₁ e₂ : Sym2 V}, e₁ ∈ p.edges → e₂ ∈ p.edges →
      Sym2.map (g : V → S) e₁ = Sym2.map (g : V → S) e₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ z w =>
        simp only [Sym2.map_mk] at heq
        have ha : a ∈ p.support := SimpleGraph.Walk.mem_support_of_mem_edges he₁ (by simp)
        have hb : b ∈ p.support := SimpleGraph.Walk.mem_support_of_mem_edges he₁ (by simp)
        have hz : z ∈ p.support := SimpleGraph.Walk.mem_support_of_mem_edges he₂ (by simp)
        have hw : w ∈ p.support := SimpleGraph.Walk.mem_support_of_mem_edges he₂ (by simp)
        rw [Sym2.eq_iff]
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hg_inj_supp ha hz h1, hg_inj_supp hb hw h2⟩
        · exact Or.inr ⟨hg_inj_supp ha hw h1, hg_inj_supp hb hz h2⟩
  have htrail : (p.map φ).IsTrail := by
    refine SimpleGraph.Walk.IsTrail.mk ?_
    rw [SimpleGraph.Walk.edges_map]
    exact List.Nodup.map_on (fun e₁ he₁ e₂ he₂ h => heq_of_map_edge he₁ he₂ h) hp.edges_nodup
  have hnotnil : p.map φ ≠ SimpleGraph.Walk.nil := by
    intro h
    have h₁ : (p.map φ).Nil := (SimpleGraph.Walk.eq_nil_iff_nil).mp h
    have h₂ : p.Nil := (SimpleGraph.Walk.nil_map_iff φ).mp h₁
    exact hp.not_nil h₂
  have hsupport_nodup : (p.map φ).support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_map, ← List.map_tail]
    exact List.Nodup.map_on (fun x hx y hy hxy =>
      hg_inj_supp (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hy) hxy) hp.support_nodup
  have hcycle : (p.map φ).IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    exact ⟨htrail, hnotnil, hsupport_nodup⟩
  exact hT (p.map φ) hcycle

/-- If G - s partitions into two spanning trees, G admits a coherent 2-coloring with respect to the incidence set of s with itself. -/
theorem op_3926_coherent_2_coloring_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V)
    (hs : graph_partitionable_into_two_spanning_trees (G.induce ({s}ᶜ : Set V))) :
    graph_has_coherent_2_coloring G (G.incidenceSet s) (G.incidenceSet s) := by
  classical
  let S : Set V := ({s}ᶜ : Set V)
  change graph_partitionable_into_two_spanning_trees (G.induce S) at hs
  obtain ⟨T₁, T₂, hUnion, hDisj, hTree₁, hTree₂⟩ := hs
  let H : SimpleGraph S := G.induce S
  let X : Set (Sym2 V) := G.incidenceSet s
  let f : Sym2 S → Sym2 V := Sym2.map (Subtype.val : S → V)
  let U₁ : Set (Sym2 V) := f '' T₁
  let U₂ : Set (Sym2 V) := f '' T₂
  obtain ⟨d⟩ := hTree₁.connected.nonempty
  have hmap_subset : U₁ ⊆ G.edgeSet ∧ U₂ ⊆ G.edgeSet := by
    constructor
    · intro e he
      rw [Set.mem_image] at he
      obtain ⟨q, hqT, rfl⟩ := he
      have hqE : q ∈ H.edgeSet := by
        rw [← hUnion]
        exact Set.mem_union_left T₂ hqT
      induction q using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := (SimpleGraph.mem_edgeSet H).mp hqE
        have hG : G.Adj (a : V) (b : V) := (SimpleGraph.induce_adj).mp hadj
        have hmem : s((a : V), (b : V)) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr hG
        simpa [f, Sym2.map_mk] using hmem
    · intro e he
      rw [Set.mem_image] at he
      obtain ⟨q, hqT, rfl⟩ := he
      have hqE : q ∈ H.edgeSet := by
        rw [← hUnion]
        exact Set.mem_union_right T₁ hqT
      induction q using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := (SimpleGraph.mem_edgeSet H).mp hqE
        have hG : G.Adj (a : V) (b : V) := (SimpleGraph.induce_adj).mp hadj
        have hmem : s((a : V), (b : V)) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr hG
        simpa [f, Sym2.map_mk] using hmem
  have hU₁_edge : U₁ ⊆ G.edgeSet := hmap_subset.1
  have hU₂_edge : U₂ ⊆ G.edgeSet := hmap_subset.2
  have hX_edge : X ⊆ G.edgeSet := fun e he => (by simpa [X] using SimpleGraph.incidenceSet_subset (G := G) s he)
  have hU₁_disj_X : Disjoint U₁ X := by
    rw [Set.disjoint_left]
    intro e heU heX
    rw [Set.mem_image] at heU
    obtain ⟨q, hqT, hqx⟩ := heU
    have heX' : e ∈ G.incidenceSet s := by simpa [X] using heX
    have hsx : s ∈ e := heX'.2
    rw [← hqx] at hsx
    rw [Sym2.mem_map] at hsx
    obtain ⟨a, ha, hval⟩ := hsx
    exact a.property hval
  have hU₂_disj_X : Disjoint U₂ X := by
    rw [Set.disjoint_left]
    intro e heU heX
    rw [Set.mem_image] at heU
    obtain ⟨q, hqT, hqx⟩ := heU
    have heX' : e ∈ G.incidenceSet s := by simpa [X] using heX
    have hsx : s ∈ e := heX'.2
    rw [← hqx] at hsx
    rw [Sym2.mem_map] at hsx
    obtain ⟨a, ha, hval⟩ := hsx
    exact a.property hval
  refine ⟨U₁ ∪ X, U₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    constructor
    · intro he
      rcases he with (heU₁ | heX) | heU₂
      · exact hU₁_edge heU₁
      · exact hX_edge heX
      · exact hU₂_edge heU₂
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp he
        by_cases has : a = s ∨ b = s
        · left; right
          refine ⟨he, ?_⟩
          rw [Sym2.mem_iff]
          rcases has with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · have ha : a ≠ s := fun h => has (Or.inl h)
          have hb : b ≠ s := fun h => has (Or.inr h)
          let a' : S := ⟨a, by simpa [S] using ha⟩
          let b' : S := ⟨b, by simpa [S] using hb⟩
          have hHad : H.Adj a' b' := by
            rw [SimpleGraph.induce_adj]
            exact hab
          have hqE : s(a', b') ∈ H.edgeSet := (SimpleGraph.mem_edgeSet H).mpr hHad
          have hqU : s(a', b') ∈ T₁ ∪ T₂ := by
            rw [hUnion]; exact hqE
          rw [Set.mem_union] at hqU
          rcases hqU with hqT₁ | hqT₂
          · left; left
            refine ⟨s(a', b'), hqT₁, ?_⟩
            simp [f, Sym2.map_mk, a', b']
          · right
            refine ⟨s(a', b'), hqT₂, ?_⟩
            simp [f, Sym2.map_mk, a', b']
  · rw [Set.disjoint_left]
    intro e he₁ he₂
    rcases he₁ with heU₁ | heX
    · rw [Set.mem_image] at heU₁ he₂
      obtain ⟨q₁, hq₁, hq₁x⟩ := heU₁
      obtain ⟨q₂, hq₂, hq₂x⟩ := he₂
      have hqeq : q₁ = q₂ :=
        Sym2.map.injective (Subtype.val_injective) (hq₁x.trans hq₂x.symm)
      exact (Set.disjoint_left.mp hDisj) hq₁ (hqeq ▸ hq₂)
    · exact (Set.disjoint_left.mp hU₂_disj_X) he₂ heX
  · have hdiff : (U₁ ∪ G.incidenceSet s) \ G.incidenceSet s = U₁ := by
      ext e
      constructor
      · intro he
        exact he.1.resolve_right he.2
      · intro he
        exact ⟨Or.inl he, fun hx => (Set.disjoint_left.mp hU₁_disj_X) he (by simpa [X] using hx)⟩
    have hA : (SimpleGraph.fromEdgeSet U₁).IsAcyclic :=
      op_3926_coherent_2_coloring_self_isAcyclic_image (S := S) (T := T₁) d hTree₁.isAcyclic
    rw [hdiff]
    exact hA
  · have hdiff : (U₁ ∪ G.incidenceSet s) \ G.incidenceSet s = U₁ := by
      ext e
      constructor
      · intro he
        exact he.1.resolve_right he.2
      · intro he
        exact ⟨Or.inl he, fun hx => (Set.disjoint_left.mp hU₁_disj_X) he (by simpa [X] using hx)⟩
    have hA : (SimpleGraph.fromEdgeSet U₁).IsAcyclic :=
      op_3926_coherent_2_coloring_self_isAcyclic_image (S := S) (T := T₁) d hTree₁.isAcyclic
    rw [hdiff]
    exact hA
  · have hdiff : U₂ \ G.incidenceSet s = U₂ := by
      ext e
      constructor
      · intro he; exact he.1
      · intro he
        exact ⟨he, fun hx => (Set.disjoint_left.mp hU₂_disj_X) he (by simpa [X] using hx)⟩
    have hA : (SimpleGraph.fromEdgeSet U₂).IsAcyclic :=
      op_3926_coherent_2_coloring_self_isAcyclic_image (S := S) (T := T₂) d hTree₂.isAcyclic
    rw [hdiff]
    exact hA
  · have hdiff : U₂ \ G.incidenceSet s = U₂ := by
      ext e
      constructor
      · intro he; exact he.1
      · intro he
        exact ⟨he, fun hx => (Set.disjoint_left.mp hU₂_disj_X) he (by simpa [X] using hx)⟩
    have hA : (SimpleGraph.fromEdgeSet U₂).IsAcyclic :=
      op_3926_coherent_2_coloring_self_isAcyclic_image (S := S) (T := T₂) d hTree₂.isAcyclic
    rw [hdiff]
    exact hA
