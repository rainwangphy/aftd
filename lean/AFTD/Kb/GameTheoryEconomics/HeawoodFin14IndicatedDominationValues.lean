import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HeawoodGraphFin14
import AFTD.Kb.GameTheoryEconomics.IndicatedDominationGameNumber
import AFTD.Kb.GameTheoryEconomics.GrundyDominationNum
import AFTD.Kb.GameTheoryEconomics.IndicatedDominationGameTurns
import AFTD.Kb.GameTheoryEconomics.GraphDominatedVertices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LegalDominatingSequence
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.C

/-!
# heawood_fin14_indicated_domination_values

Topic: combinatorial_games   Node: 44e962be6066

Provenance: helper lemma. First half of arXiv:2611.38026 (The Heawood graph and the indicated domination game), Theorem 2.3.

For the Heawood graph heawood_graph_fin14 (with any decidability instance of its adjacency): its indicated domination number is 8, its Grundy domination number is 8 and its independence number SimpleGraph.indepNum is 7.
-/

lemma in1412_mem_dom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) : x ∈ graph_dominated_vertices G S ↔ (x ∈ S ∨ ∃ s ∈ S, G.Adj s x) := by
  simp [graph_dominated_vertices]

lemma in1412_mem_dom1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u x : V) : x ∈ graph_dominated_vertices G {u} ↔ (x = u ∨ G.Adj u x) := by
  simp [graph_dominated_vertices]

lemma in1412_dom_insert {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) :
    graph_dominated_vertices G S ∪ graph_dominated_vertices G {u} = graph_dominated_vertices G (insert u S) := by
  ext x
  simp only [Finset.mem_union, in1412_mem_dom, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_left]
  constructor
  · rintro ((h | ⟨s, hs, h⟩) | h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨s, Or.inr hs, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨u, Or.inl rfl, h⟩
  · rintro ((h | h) | ⟨s, rfl | hs, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr ⟨s, hs, h⟩)

/-- every turn dominates a new vertex -/
lemma in1412_turns_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (fuel : ℕ) : ∀ D : Finset V, indicated_domination_game_turns G fuel D ≤ Dᶜ.card := by
  induction fuel with
  | zero => intro D; simp [indicated_domination_game_turns]
  | succ fuel ih =>
    intro D
    rw [indicated_domination_game_turns]
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      have h1 := Finset.inf'_le (fun v => (graph_dominated_vertices G {v}).sup (fun u =>
        indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {u}))) hv
      have h2 : (graph_dominated_vertices G {v}).sup (fun u =>
          indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {u})) + 1 ≤ Dᶜ.card := by
        have hpos : 0 < Dᶜ.card := Finset.card_pos.mpr ⟨v, hv⟩
        have : (graph_dominated_vertices G {v}).sup (fun u =>
            indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {u})) ≤ Dᶜ.card - 1 := by
          refine Finset.sup_le ?_
          intro u hu
          refine (ih _).trans ?_
          have hlt : (D ∪ graph_dominated_vertices G {u})ᶜ.card < Dᶜ.card := by
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx ⊢
              exact hx.1
            · intro hsub
              have := hsub hv
              simp only [Finset.mem_compl, Finset.mem_union, not_or] at this
              apply this.2
              rw [in1412_mem_dom1] at hu ⊢
              rcases hu with h | h
              · exact Or.inl h.symm
              · exact Or.inr h.symm
          omega
        omega
      omega
    · exact Nat.zero_le _

/-- if every undominated vertex can be dominated alone, the game lasts -/
lemma in1412_turns_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (fuel : ℕ) : ∀ D : Finset V,
      (∀ v ∈ Dᶜ, ∃ w ∈ graph_dominated_vertices G {v}, D ∪ graph_dominated_vertices G {w} = insert v D) →
      min fuel Dᶜ.card ≤ indicated_domination_game_turns G fuel D := by
  induction fuel with
  | zero => intro D _; simp
  | succ fuel ih =>
    intro D hP
    rw [indicated_domination_game_turns]
    split_ifs with h
    · have : min fuel (Dᶜ.card - 1) ≤ Dᶜ.inf' h (fun v => (graph_dominated_vertices G {v}).sup (fun u =>
          indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {u}))) := by
        refine (Finset.le_inf'_iff _ _).mpr ?_
        intro v hv
        obtain ⟨w, hw, hDw⟩ := hP v hv
        refine le_trans ?_ (Finset.le_sup (f := fun u =>
          indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {u})) hw)
        show _ ≤ indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {w})
        rw [hDw]
        have hc : (insert v D)ᶜ.card = Dᶜ.card - 1 := by
          have : (insert v D)ᶜ = Dᶜ.erase v := by
            ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [this, Finset.card_erase_of_mem hv]
        rw [← hc]
        refine ih _ ?_
        intro v' hv'
        simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hv'
        obtain ⟨w', hw', hDw'⟩ := hP v' (Finset.mem_compl.mpr hv'.2)
        refine ⟨w', hw', ?_⟩
        rw [Finset.insert_union, hDw', Finset.insert_comm]
      have hpos : 0 < Dᶜ.card := Finset.card_pos.mpr h
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h]

/-- if any four selections leave at most four vertices, the game takes at most eight turns -/
lemma in1412_turns_le_eight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H4 : ∀ S : Finset V, S.card = 4 → (graph_dominated_vertices G S)ᶜ.card ≤ 4) :
    ∀ j fuel, ∀ S : Finset V, S.card + j = 4 →
      indicated_domination_game_turns G fuel (graph_dominated_vertices G S) ≤ 4 + j := by
  intro j
  induction j with
  | zero =>
    intro fuel S hS
    exact (in1412_turns_le G fuel _).trans ((H4 S (by omega)).trans (by omega))
  | succ j ih =>
    intro fuel S hS
    cases fuel with
    | zero => simp [indicated_domination_game_turns]
    | succ fuel =>
      rw [indicated_domination_game_turns]
      split_ifs with h
      · obtain ⟨v, hv⟩ := h
        have h1 := Finset.inf'_le (fun v => (graph_dominated_vertices G {v}).sup (fun u =>
          indicated_domination_game_turns G fuel (graph_dominated_vertices G S ∪ graph_dominated_vertices G {u}))) hv
        have h2 : (graph_dominated_vertices G {v}).sup (fun u =>
            indicated_domination_game_turns G fuel (graph_dominated_vertices G S ∪ graph_dominated_vertices G {u}))
            ≤ 4 + j := by
          refine Finset.sup_le ?_
          intro u hu
          rw [in1412_dom_insert]
          refine ih fuel _ ?_
          have huS : u ∉ S := by
            intro huS
            rw [Finset.mem_compl, in1412_mem_dom] at hv
            apply hv
            rw [in1412_mem_dom1] at hu
            rcases hu with h | h
            · exact Or.inl (h ▸ huS)
            · exact Or.inr ⟨u, huS, h.symm⟩
          rw [Finset.card_insert_of_notMem huS]; omega
        omega
      · omega

@[instance_reducible] def in1412_dec : DecidableRel heawood_graph_fin14.Adj := fun i j =>
  inferInstanceAs (Decidable (i = j + 1 ∨ j = i + 1 ∨ (j.val % 2 = 0 ∧ i = j + 5) ∨ (i.val % 2 = 0 ∧ j = i + 5)))

lemma in1412_H4raw : ∀ a b c d : Fin 14, (a < b ∧ b < c ∧ c < d) →
    (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {a, b, c, d})ᶜ.card ≤ 4 := by
  decide +kernel

lemma in1412_F2raw : ∀ v1 : Fin 14, (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v1})ᶜ.Nonempty ∧
    ∀ v2 ∈ (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v1})ᶜ,
    ∃ u2 ∈ @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v2},
      (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v1} ∪
        @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {u2})ᶜ.card = 6 ∧
      ∀ v ∈ (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v1} ∪
        @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {u2})ᶜ,
        ∃ w ∈ @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v},
          (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v1} ∪
            @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {u2}) ∪
            @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {w} =
          insert v (@graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {v1} ∪
            @graph_dominated_vertices _ _ _ heawood_graph_fin14 in1412_dec {u2}) := by
  decide +kernel

lemma in1412_H4' [inst : DecidableRel heawood_graph_fin14.Adj] : ∀ a b c d : Fin 14, (a < b ∧ b < c ∧ c < d) →
    (graph_dominated_vertices heawood_graph_fin14 {a, b, c, d})ᶜ.card ≤ 4 := by
  obtain rfl : inst = in1412_dec := Subsingleton.elim _ _
  exact in1412_H4raw

lemma in1412_F2 [inst : DecidableRel heawood_graph_fin14.Adj] : ∀ v1 : Fin 14,
    (graph_dominated_vertices heawood_graph_fin14 {v1})ᶜ.Nonempty ∧
    ∀ v2 ∈ (graph_dominated_vertices heawood_graph_fin14 {v1})ᶜ,
    ∃ u2 ∈ graph_dominated_vertices heawood_graph_fin14 {v2},
      (graph_dominated_vertices heawood_graph_fin14 {v1} ∪ graph_dominated_vertices heawood_graph_fin14 {u2})ᶜ.card = 6 ∧
      ∀ v ∈ (graph_dominated_vertices heawood_graph_fin14 {v1} ∪ graph_dominated_vertices heawood_graph_fin14 {u2})ᶜ,
        ∃ w ∈ graph_dominated_vertices heawood_graph_fin14 {v},
          (graph_dominated_vertices heawood_graph_fin14 {v1} ∪ graph_dominated_vertices heawood_graph_fin14 {u2}) ∪
            graph_dominated_vertices heawood_graph_fin14 {w} =
          insert v (graph_dominated_vertices heawood_graph_fin14 {v1} ∪ graph_dominated_vertices heawood_graph_fin14 {u2}) := by
  obtain rfl : inst = in1412_dec := Subsingleton.elim _ _
  exact in1412_F2raw

lemma in1412_indicated [inst : DecidableRel heawood_graph_fin14.Adj] :
    indicated_domination_game_number heawood_graph_fin14 = 8 := by
  apply le_antisymm
  · have H4 : ∀ S : Finset (Fin 14), S.card = 4 →
        (graph_dominated_vertices heawood_graph_fin14 S)ᶜ.card ≤ 4 := by
      intro S hS
      have hr := Finset.image_orderEmbOfFin_univ S hS
      have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      rw [hu] at hr
      simp only [Finset.image_insert, Finset.image_singleton] at hr
      rw [← hr]
      have hm := (S.orderEmbOfFin hS).strictMono
      exact in1412_H4' _ _ _ _ ⟨hm (by decide), hm (by decide), hm (by decide)⟩
    have h1 := in1412_turns_le_eight heawood_graph_fin14 H4 4 14 ∅ (by simp)
    have h0 : graph_dominated_vertices heawood_graph_fin14 ∅ = ∅ := by
      ext x; simp [in1412_mem_dom]
    rw [h0] at h1
    simpa [indicated_domination_game_number] using h1
  · unfold indicated_domination_game_number
    simp only [Finset.card_univ, Fintype.card_fin]
    show 8 ≤ indicated_domination_game_turns heawood_graph_fin14 (13 + 1) ∅
    rw [indicated_domination_game_turns]
    split_ifs with h
    · have : 7 ≤ (∅ : Finset (Fin 14))ᶜ.inf' h (fun v => (graph_dominated_vertices heawood_graph_fin14 {v}).sup (fun u =>
          indicated_domination_game_turns heawood_graph_fin14 13 (∅ ∪ graph_dominated_vertices heawood_graph_fin14 {u}))) := by
        refine (Finset.le_inf'_iff _ _).mpr ?_
        intro v1 _
        have hv1 : v1 ∈ graph_dominated_vertices heawood_graph_fin14 {v1} := by
          rw [in1412_mem_dom1]; exact Or.inl rfl
        refine le_trans ?_ (Finset.le_sup (f := fun u =>
          indicated_domination_game_turns heawood_graph_fin14 13 (∅ ∪ graph_dominated_vertices heawood_graph_fin14 {u})) hv1)
        show 7 ≤ indicated_domination_game_turns heawood_graph_fin14 (12 + 1) (∅ ∪ graph_dominated_vertices heawood_graph_fin14 {v1})
        rw [Finset.empty_union]
        obtain ⟨hne, h2⟩ := in1412_F2 v1
        rw [indicated_domination_game_turns, dif_pos hne]
        have : 6 ≤ (graph_dominated_vertices heawood_graph_fin14 {v1})ᶜ.inf' hne (fun v => (graph_dominated_vertices heawood_graph_fin14 {v}).sup (fun u =>
            indicated_domination_game_turns heawood_graph_fin14 12 (graph_dominated_vertices heawood_graph_fin14 {v1} ∪ graph_dominated_vertices heawood_graph_fin14 {u}))) := by
          refine (Finset.le_inf'_iff _ _).mpr ?_
          intro v2 hv2
          obtain ⟨u2, hu2, hcard, hP⟩ := h2 v2 hv2
          refine le_trans ?_ (Finset.le_sup (f := fun u =>
            indicated_domination_game_turns heawood_graph_fin14 12 (graph_dominated_vertices heawood_graph_fin14 {v1} ∪ graph_dominated_vertices heawood_graph_fin14 {u})) hu2)
          have h3 := in1412_turns_ge heawood_graph_fin14 12 _ hP
          rw [hcard] at h3
          simpa using h3
        omega
      omega
    · exact (h ⟨0, by simp⟩).elim

/-- prefixes of a legal sequence: distinct terms, strictly growing dominated set -/
lemma in1412_legal_prefix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (hl : legal_dominating_sequence G l) :
    ∀ i, i ≤ l.length → (l.take i).toFinset.card = i ∧
      ∀ j, j ≤ i → (graph_dominated_vertices G (l.take j).toFinset).card + (i - j) ≤
        (graph_dominated_vertices G (l.take i).toFinset).card := by
  intro i
  induction i with
  | zero => intro _; refine ⟨by simp, fun j hj => ?_⟩; obtain rfl : j = 0 := by omega
            simp
  | succ i ih =>
    intro hi
    have hi' : i < l.length := by omega
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨x, hx1, hx2⟩ := hl.1 ⟨i, hi'⟩
    have htake : (l.take (i + 1)).toFinset = insert l[i] (l.take i).toFinset := by
      rw [List.take_succ_eq_append_getElem hi']
      ext y; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto
    have hx1' : x ∈ graph_dominated_vertices G {l[i]} := hx1
    have hnot : l[i] ∉ (l.take i).toFinset := by
      intro hmem
      apply hx2
      rw [in1412_mem_dom1] at hx1'
      rw [in1412_mem_dom]
      rcases hx1' with h | h
      · exact Or.inl (h ▸ hmem)
      · exact Or.inr ⟨_, hmem, h⟩
    have hlt : (graph_dominated_vertices G (l.take i).toFinset).card + 1 ≤
        (graph_dominated_vertices G (l.take (i + 1)).toFinset).card := by
      rw [htake, ← in1412_dom_insert]
      refine Nat.succ_le_of_lt (Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub => hx2 (hsub ?_)⟩)
      exact Finset.mem_union_right _ hx1'
    refine ⟨by rw [htake, Finset.card_insert_of_notMem hnot, h1], fun j hj => ?_⟩
    by_cases hji : j = i + 1
    · subst hji; simp
    · have := h2 j (by omega)
      omega

lemma in1412_legal_len {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H4 : ∀ S : Finset V, S.card = 4 → (graph_dominated_vertices G S)ᶜ.card ≤ 4)
    (l : List V) (hl : legal_dominating_sequence G l) : l.length ≤ 8 := by
  by_contra hlen
  have hp := in1412_legal_prefix G l hl
  obtain ⟨h4, -⟩ := hp 4 (by omega)
  obtain ⟨-, h9⟩ := hp l.length le_rfl
  have h := h9 4 (by omega)
  have hH := H4 _ h4
  rw [Finset.card_compl] at hH
  have hle := Finset.card_le_univ (graph_dominated_vertices G (l.take l.length).toFinset)
  omega

lemma in1412_legal8raw : @legal_dominating_sequence _ _ _ heawood_graph_fin14 in1412_dec [0, 1, 2, 3, 4, 5, 6, 7] := by
  unfold legal_dominating_sequence
  decide +kernel

lemma in1412_H4 [DecidableRel heawood_graph_fin14.Adj] : ∀ S : Finset (Fin 14), S.card = 4 →
    (graph_dominated_vertices heawood_graph_fin14 S)ᶜ.card ≤ 4 := by
  intro S hS
  have hr := Finset.image_orderEmbOfFin_univ S hS
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu] at hr
  simp only [Finset.image_insert, Finset.image_singleton] at hr
  rw [← hr]
  have hm := (S.orderEmbOfFin hS).strictMono
  exact in1412_H4' _ _ _ _ ⟨hm (by decide), hm (by decide), hm (by decide)⟩

lemma in1412_grundy [inst : DecidableRel heawood_graph_fin14.Adj] :
    grundy_domination_num heawood_graph_fin14 = 8 := by
  unfold grundy_domination_num
  have hub : ∀ t ∈ List.length '' {l : List (Fin 14) | legal_dominating_sequence heawood_graph_fin14 l}, t ≤ 8 := by
    rintro t ⟨l, hl, rfl⟩
    exact in1412_legal_len _ in1412_H4 l hl
  have h8 : legal_dominating_sequence heawood_graph_fin14 [0, 1, 2, 3, 4, 5, 6, 7] := by
    obtain rfl : inst = in1412_dec := Subsingleton.elim _ _
    exact in1412_legal8raw
  apply le_antisymm
  · exact csSup_le ⟨8, ⟨_, h8, rfl⟩⟩ hub
  · exact le_csSup ⟨8, hub⟩ ⟨_, h8, rfl⟩

lemma in1412_pair : ∀ a b : Fin 14, a ≠ b → a.val / 2 = b.val / 2 → heawood_graph_fin14.Adj a b := by
  unfold heawood_graph_fin14
  decide

lemma in1412_even : ∀ a b : Fin 14, a.val % 2 = 0 → b.val % 2 = 0 → ¬ heawood_graph_fin14.Adj a b := by
  unfold heawood_graph_fin14
  decide

lemma in1412_indep : heawood_graph_fin14.indepNum = 7 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := heawood_graph_fin14.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have := Finset.card_le_card_of_injOn (s := s) (t := Finset.range 7) (fun v => v.val / 2)
      (fun v _ => by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (fun a ha b hb hab => by
        by_contra hne
        exact hs.isIndepSet ha hb hne (in1412_pair a b hne hab))
    simpa using this
  · have h : heawood_graph_fin14.IsIndepSet ((Finset.univ.filter (fun v : Fin 14 => v.val % 2 = 0) : Finset (Fin 14)) : Set (Fin 14)) := by
      intro a ha b hb _
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      exact in1412_even a b ha hb
    have := h.card_le_indepNum
    have hc : (Finset.univ.filter (fun v : Fin 14 => v.val % 2 = 0)).card = 7 := by decide
    omega

theorem heawood_fin14_indicated_domination_values [DecidableRel heawood_graph_fin14.Adj] :
    indicated_domination_game_number heawood_graph_fin14 = 8 ∧ grundy_domination_num heawood_graph_fin14 = 8 ∧ heawood_graph_fin14.indepNum = 7 := ⟨in1412_indicated, in1412_grundy, in1412_indep⟩
