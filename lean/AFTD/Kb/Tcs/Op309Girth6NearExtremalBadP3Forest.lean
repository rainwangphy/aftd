import AFTD.Prelude
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.Tcs.SimpleGraphIsRichNeighborColoring
import AFTD.Kb.Tcs.Op309Girth6SpliceRingGraphProperties
import AFTD.Kb.Tcs.Op309Girth6SpliceRingP3ForestProperties

/-!
# op309_girth6_near_extremal_bad_p3_forest

Topic: graphs   Node: dcb1d2c59ef6

Provenance: helper lemma. OP-309; experiments 41697, 41698, 41701, 41713, 41722, and 41726, with the 56-vertex block from experiments 40692 and 40694.

For every positive m there is a connected cubic girth-at-least-six graph on 16+56m vertices with a non-selected-rich-colorable totally dominating P3 forest leaving 1+20m uncovered vertices, and another selected-rich forest leaving 4+20m uncovered vertices.
-/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 4000000

theorem in1335_obs :
    ∀ c7_11 : Fin 5,
    ∀ c1_11 : Fin 5, c7_11 ≠ c1_11 →
    ∀ c3_11 : Fin 5, c7_11 ≠ c3_11 → c1_11 ≠ c3_11 →
    ∀ c7_15 : Fin 5, c7_11 ≠ c7_15 → c1_11 ≠ c7_15 → c3_11 ≠ c7_15 →
    ∀ c7_14 : Fin 5, c7_11 ≠ c7_14 → c1_11 ≠ c7_14 → c3_11 ≠ c7_14 → c7_15 ≠ c7_14 →
    ∀ c5_14 : Fin 5, c7_11 ≠ c5_14 → c7_15 ≠ c5_14 → c7_14 ≠ c5_14 →
    ∀ c4_14 : Fin 5, c7_11 ≠ c4_14 → c7_15 ≠ c4_14 → c7_14 ≠ c4_14 → c5_14 ≠ c4_14 →
    ∀ c4_9 : Fin 5, c3_11 ≠ c4_9 → c4_14 ≠ c4_9 →
    ∀ c6_13 : Fin 5, c1_11 ≠ c6_13 → c4_14 ≠ c6_13 → c4_9 ≠ c6_13 →
    ∀ c4_13 : Fin 5, c1_11 ≠ c4_13 → c4_14 ≠ c4_13 → c4_9 ≠ c4_13 → c6_13 ≠ c4_13 →
    ∀ c1_13 : Fin 5, c1_11 ≠ c1_13 → c4_14 ≠ c1_13 → c4_9 ≠ c1_13 → c6_13 ≠ c1_13 → c4_13 ≠ c1_13 →
    ∀ c1_8 : Fin 5, c1_11 ≠ c1_8 → c6_13 ≠ c1_8 → c4_13 ≠ c1_8 → c1_13 ≠ c1_8 →
    ∀ c0_10 : Fin 5, c5_14 ≠ c0_10 → c4_9 ≠ c0_10 → c6_13 ≠ c0_10 →
    ∀ c0_8 : Fin 5, c4_9 ≠ c0_8 → c1_8 ≠ c0_8 → c0_10 ≠ c0_8 →
    ∀ c0_9 : Fin 5, c3_11 ≠ c0_9 → c4_9 ≠ c0_9 → c0_10 ≠ c0_9 → c0_8 ≠ c0_9 →
    ∀ c3_9 : Fin 5, c3_11 ≠ c3_9 → c4_9 ≠ c3_9 → c0_10 ≠ c3_9 → c0_8 ≠ c3_9 → c0_9 ≠ c3_9 →
    ∀ c3_12 : Fin 5, c3_11 ≠ c3_12 → c4_9 ≠ c3_12 → c0_9 ≠ c3_12 → c3_9 ≠ c3_12 →
    ∀ c2_15 : Fin 5, c7_15 ≠ c2_15 → c1_8 ≠ c2_15 → c0_8 ≠ c2_15 → c3_12 ≠ c2_15 →
    ∀ c5_12 : Fin 5, c5_14 ≠ c5_12 → c0_10 ≠ c5_12 → c3_12 ≠ c5_12 → c2_15 ≠ c5_12 →
    ∀ c2_8 : Fin 5, c1_8 ≠ c2_8 → c0_8 ≠ c2_8 → c3_12 ≠ c2_8 → c2_15 ≠ c2_8 → c5_12 ≠ c2_8 →
    ∀ c2_12 : Fin 5, c1_8 ≠ c2_12 → c0_8 ≠ c2_12 → c3_12 ≠ c2_12 → c2_15 ≠ c2_12 → c5_12 ≠ c2_12 → c2_8 ≠ c2_12 →
    ∀ c5_10 : Fin 5, c5_14 ≠ c5_10 → c6_13 ≠ c5_10 → c0_10 ≠ c5_10 → c5_12 ≠ c5_10 →
    ∀ c6_10 : Fin 5, c5_14 ≠ c6_10 → c6_13 ≠ c6_10 → c0_10 ≠ c6_10 → c5_12 ≠ c6_10 → c5_10 ≠ c6_10 →
    False := by
  decide +kernel


def in1335_vA (m a : ℕ) : Fin (16 + 56 * m) := ⟨a % 16, by omega⟩

theorem in1335_vA_blk (m a : ℕ) : in1335_blk (in1335_vA m a).val = 0 := by
  show in1335_blk (a % 16) = 0
  unfold in1335_blk; rw [if_pos (Nat.mod_lt _ (by norm_num))]
theorem in1335_vA_lab (m a : ℕ) (ha : a < 16) : in1335_lab (in1335_vA m a).val = a := by
  show in1335_lab (a % 16) = a
  unfold in1335_lab; rw [if_pos (Nat.mod_lt _ (by norm_num))]; omega
theorem in1335_vA_inj (m a b : ℕ) (ha : a < 16) (hb : b < 16)
    (h : in1335_vA m a = in1335_vA m b) : a = b := by
  have := congrArg Fin.val h
  simp only [in1335_vA] at this
  omega
theorem in1335_vA_adj (m a b : ℕ) (ha : a < 16) (hb : b < 16) (h : in1335_I a b = true) :
    (in1335_G m).Adj (in1335_vA m a) (in1335_vA m b) :=
  Or.inl ⟨by rw [in1335_vA_blk, in1335_vA_blk], by rw [in1335_vA_lab m a ha, in1335_vA_lab m b hb]; exact h⟩

theorem in1335_noncol (m : ℕ) (col : (in1335_G m).lineGraph.Coloring (Fin 5)) :
    ¬ ∀ e ∈ in1335_R true m, simple_graph_edge_is_rich (in1335_G m) col e := by
  intro hr
  obtain ⟨gc, hgc⟩ : ∃ gc : ℕ → ℕ → Fin 5, ∀ a b (h : (in1335_G m).Adj (in1335_vA m a) (in1335_vA m b)),
      gc a b = col ⟨s(in1335_vA m a, in1335_vA m b), (SimpleGraph.mem_edgeSet _).2 h⟩ := by
    classical
    exact ⟨fun a b => if h : (in1335_G m).Adj (in1335_vA m a) (in1335_vA m b) then
      col ⟨s(in1335_vA m a, in1335_vA m b), (SimpleGraph.mem_edgeSet _).2 h⟩ else 0,
      fun a b h => dif_pos h⟩
  have hsym : ∀ a b, a < 16 → b < 16 → in1335_I a b = true → gc a b = gc b a := by
    intro a b ha hb h
    have h1 := in1335_vA_adj m a b ha hb h
    rw [hgc a b h1, hgc b a h1.symm]
    exact congrArg col (Subtype.ext Sym2.eq_swap)
  have hmm : ∀ a b, a < 16 → b < 16 → in1335_I a b = true → gc (min a b) (max a b) = gc a b := by
    intro a b ha hb h
    rcases le_total a b with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1]
    · rw [min_eq_right h1, max_eq_left h1]
      exact hsym b a hb ha (by rw [in1335_I_symm]; exact h)
  have hP1 : ∀ a b d, (a < 16 ∧ b < 16 ∧ d < 16 ∧ in1335_I a b = true ∧ in1335_I a d = true ∧ b ≠ d) →
      gc (min a b) (max a b) ≠ gc (min a d) (max a d) := by
    rintro a b d ⟨ha, hb, hd, i1, i2, hne⟩
    have h1 := in1335_vA_adj m a b ha hb i1
    have h2 := in1335_vA_adj m a d ha hd i2
    rw [hmm a b ha hb i1, hmm a d ha hd i2, hgc a b h1, hgc a d h2]
    apply col.valid
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => ?_, in1335_vA m a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have h3 : s(in1335_vA m a, in1335_vA m b) = s(in1335_vA m a, in1335_vA m d) := congrArg Subtype.val h
    exact hne (in1335_vA_inj m b d hb hd (Sym2.congr_right.1 h3))
  have hP2 : ∀ a b z w, (a < 16 ∧ b < 16 ∧ z < 16 ∧ w < 16 ∧ (a, b) ∈ in1335_FL true ∧
      in1335_I a z = true ∧ in1335_I b w = true ∧ z ≠ b ∧ w ≠ a) →
      gc (min a z) (max a z) ≠ gc (min b w) (max b w) := by
    rintro a b z w ⟨ha, hb, hz, hw, hF, i1, i2, n1, n2⟩
    have hab := in1335_vA_adj m a b ha hb (in1335_tF1 true _ hF).2.2.2
    have h1 := in1335_vA_adj m a z ha hz i1
    have h2 := in1335_vA_adj m b w hb hw i2
    have nab : a ≠ b := fun h => hab.ne (by rw [h])
    rw [hmm a z ha hz i1, hmm b w hb hw i2, hgc a z h1, hgc b w h2]
    have he : (⟨s(in1335_vA m a, in1335_vA m b), (SimpleGraph.mem_edgeSet _).2 hab⟩ :
        (in1335_G m).edgeSet) ∈ in1335_R true m :=
      (in1335_mem_R true m _).2 ⟨in1335_vA m a, in1335_vA m b, rfl,
        by rw [in1335_vA_blk, in1335_vA_blk],
        by rw [in1335_vA_lab m a ha, in1335_vA_lab m b hb]; exact hF⟩
    refine hr _ he _ _ ?_ ?_ ?_
    · rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h => ?_, in1335_vA m a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      have h3 : s(in1335_vA m a, in1335_vA m b) = s(in1335_vA m a, in1335_vA m z) := congrArg Subtype.val h
      exact n1 (in1335_vA_inj m z b hz hb (Sym2.congr_right.1 h3).symm)
    · rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h => ?_, in1335_vA m b, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      have h3 : s(in1335_vA m a, in1335_vA m b) = s(in1335_vA m b, in1335_vA m w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 h3 with ⟨q, -⟩ | ⟨q, -⟩
      · exact nab (in1335_vA_inj m a b ha hb q)
      · exact n2 (in1335_vA_inj m w a hw ha q.symm)
    · intro h
      have h3 : s(in1335_vA m a, in1335_vA m z) = s(in1335_vA m b, in1335_vA m w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 h3 with ⟨q, -⟩ | ⟨-, q⟩
      · exact nab (in1335_vA_inj m a b ha hb q)
      · exact n1 (in1335_vA_inj m z b hz hb q)
  exact in1335_obs (gc 7 11) (gc 1 11) ((hP1 11 1 7 (by decide))).symm (gc 3 11) ((hP1 11 3 7 (by decide))).symm (hP1 11 1 3 (by decide)) (gc 7 15) (hP1 7 11 15 (by decide)) ((hP2 7 11 15 1 (by decide))).symm ((hP2 7 11 15 3 (by decide))).symm (gc 7 14) (hP1 7 11 14 (by decide)) ((hP2 7 11 14 1 (by decide))).symm ((hP2 7 11 14 3 (by decide))).symm ((hP1 7 14 15 (by decide))).symm (gc 5 14) (hP2 7 14 11 5 (by decide)) (hP2 7 14 15 5 (by decide)) ((hP1 14 5 7 (by decide))).symm (gc 4 14) (hP2 7 14 11 4 (by decide)) (hP2 7 14 15 4 (by decide)) ((hP1 14 4 7 (by decide))).symm ((hP1 14 4 5 (by decide))).symm (gc 4 9) ((hP2 9 3 4 11 (by decide))).symm ((hP1 4 9 14 (by decide))).symm (gc 6 13) ((hP2 13 1 6 11 (by decide))).symm ((hP2 13 4 6 14 (by decide))).symm ((hP2 13 4 6 9 (by decide))).symm (gc 4 13) ((hP2 13 1 4 11 (by decide))).symm ((hP1 4 13 14 (by decide))).symm (hP1 4 9 13 (by decide)) ((hP1 13 4 6 (by decide))).symm (gc 1 13) (hP1 1 11 13 (by decide)) ((hP2 13 4 1 14 (by decide))).symm ((hP2 13 4 1 9 (by decide))).symm ((hP1 13 1 6 (by decide))).symm ((hP1 13 1 4 (by decide))).symm (gc 1 8) ((hP1 1 8 11 (by decide))).symm (hP2 13 1 6 8 (by decide)) (hP2 13 1 4 8 (by decide)) ((hP1 1 8 13 (by decide))).symm (gc 0 10) ((hP2 10 5 0 14 (by decide))).symm (hP2 9 0 4 10 (by decide)) ((hP2 10 6 0 13 (by decide))).symm (gc 0 8) (hP2 9 0 4 8 (by decide)) ((hP1 8 0 1 (by decide))).symm ((hP1 0 8 10 (by decide))).symm (gc 0 9) ((hP2 9 3 0 11 (by decide))).symm ((hP1 9 0 4 (by decide))).symm ((hP1 0 9 10 (by decide))).symm (hP1 0 8 9 (by decide)) (gc 3 9) ((hP1 3 9 11 (by decide))).symm ((hP1 9 3 4 (by decide))).symm ((hP2 9 0 3 10 (by decide))).symm ((hP2 9 0 3 8 (by decide))).symm (hP1 9 0 3 (by decide)) (gc 3 12) (hP1 3 11 12 (by decide)) (hP2 9 3 4 12 (by decide)) (hP2 9 3 0 12 (by decide)) (hP1 3 9 12 (by decide)) (gc 2 15) ((hP1 15 2 7 (by decide))).symm ((hP2 2 8 15 1 (by decide))).symm ((hP2 2 8 15 0 (by decide))).symm ((hP2 2 12 15 3 (by decide))).symm (gc 5 12) ((hP1 5 12 14 (by decide))).symm (hP2 10 5 0 12 (by decide)) (hP1 12 3 5 (by decide)) (hP2 2 12 15 5 (by decide)) (gc 2 8) (hP1 8 1 2 (by decide)) (hP1 8 0 2 (by decide)) ((hP2 2 12 8 3 (by decide))).symm ((hP1 2 8 15 (by decide))).symm ((hP2 2 12 8 5 (by decide))).symm (gc 2 12) ((hP2 2 8 12 1 (by decide))).symm ((hP2 2 8 12 0 (by decide))).symm ((hP1 12 2 3 (by decide))).symm ((hP1 2 12 15 (by decide))).symm ((hP1 12 2 5 (by decide))).symm (hP1 2 8 12 (by decide)) (gc 5 10) ((hP1 5 10 14 (by decide))).symm ((hP2 10 6 5 13 (by decide))).symm (hP1 10 0 5 (by decide)) ((hP1 5 10 12 (by decide))).symm (gc 6 10) ((hP2 10 5 6 14 (by decide))).symm ((hP1 6 10 13 (by decide))).symm (hP1 10 0 6 (by decide)) ((hP2 10 5 6 12 (by decide))).symm (hP1 10 5 6 (by decide))

def in1335_CM (a b : ℕ) : ℕ := (([[0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD a []).getD b 0
def in1335_cS (a b : ℕ) : ℕ := in1335_CM (min a b) (max a b) % 5

theorem in1335_cS_symm (a b : ℕ) : in1335_cS a b = in1335_cS b a := by
  unfold in1335_cS; rw [min_comm, max_comm]
theorem in1335_cS_lt (a b : ℕ) : in1335_cS a b < 5 := Nat.mod_lt _ (by norm_num)

theorem in1335_tK1 : ∀ a, a < 72 → ∀ b ∈ in1335_NH a, ∀ d ∈ in1335_NH a, b ≠ d →
    ¬ ((a = 6 ∨ a = 15 ∨ a = 16 ∨ a = 52) ∧ (b = 6 ∨ b = 15 ∨ b = 16 ∨ b = 52) ∧
      (d = 6 ∨ d = 15 ∨ d = 16 ∨ d = 52)) → in1335_cS a b ≠ in1335_cS a d := by decide +kernel
theorem in1335_tK2 : ∀ p ∈ in1335_FL false, ∀ z ∈ in1335_NH p.1, z ≠ p.2 →
    ∀ w ∈ in1335_NH p.2, w ≠ p.1 → in1335_cS p.1 z ≠ in1335_cS p.2 w := by decide +kernel

def in1335_colS (m : ℕ) : Sym2 (Fin (16 + 56 * m)) → Fin 5 :=
  Sym2.lift ⟨fun u v => ⟨in1335_cS (in1335_lab u.val) (in1335_lab v.val), in1335_cS_lt _ _⟩,
    fun _ _ => Fin.ext (in1335_cS_symm _ _)⟩

theorem in1335_KP (m : ℕ) (hm : 1 ≤ m) (x y z : Fin (16 + 56 * m))
    (hy : (in1335_G m).Adj x y) (hz : (in1335_G m).Adj x z) (hne : y ≠ z) :
    in1335_colS m s(x, y) ≠ in1335_colS m s(x, z) := by
  intro h
  have h' : in1335_cS (in1335_lab x.val) (in1335_lab y.val) =
      in1335_cS (in1335_lab x.val) (in1335_lab z.val) := congrArg Fin.val h
  exact in1335_tK1 _ (in1335_lab_lt _) _ (in1335_hom m _ _ hm hy) _ (in1335_hom m _ _ hm hz)
    (fun e => hne (Fin.ext (in1335_inj m _ _ _ hm hy hz e)))
    (fun ⟨px, py, pz⟩ => hne (Fin.ext (in1335_port m _ _ _ hy hz px py pz))) h'

theorem in1335_KV (m : ℕ) (hm : 1 ≤ m) (e f : Sym2 (Fin (16 + 56 * m)))
    (he : e ∈ (in1335_G m).edgeSet) (hf : f ∈ (in1335_G m).edgeSet) (hne : e ≠ f)
    (x : Fin (16 + 56 * m)) (xe : x ∈ e) (xf : x ∈ f) : in1335_colS m e ≠ in1335_colS m f := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 xe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
  exact in1335_KP m hm x y z ((SimpleGraph.mem_edgeSet _).1 he) ((SimpleGraph.mem_edgeSet _).1 hf)
    (fun h => hne (by rw [h]))

theorem in1335_KR1 (m : ℕ) (hm : 1 ≤ m) (u v z w : Fin (16 + 56 * m))
    (hb : in1335_blk u.val = in1335_blk v.val)
    (hF : (in1335_lab u.val, in1335_lab v.val) ∈ in1335_FL false)
    (hz : (in1335_G m).Adj u z) (hw : (in1335_G m).Adj v w) (nz : z ≠ v) (nw : w ≠ u) :
    in1335_colS m s(u, z) ≠ in1335_colS m s(v, w) := by
  have huv := in1335_FA false m u v hb hF
  intro h
  have h' : in1335_cS (in1335_lab u.val) (in1335_lab z.val) =
      in1335_cS (in1335_lab v.val) (in1335_lab w.val) := congrArg Fin.val h
  exact in1335_tK2 _ hF _ (in1335_hom m _ _ hm hz)
    (fun e => nz (Fin.ext (in1335_inj m _ _ _ hm hz huv e))) _ (in1335_hom m _ _ hm hw)
    (fun e => nw (Fin.ext (in1335_inj m _ _ _ hm hw huv.symm e))) h'

theorem in1335_KR (m : ℕ) (hm : 1 ≤ m) (u v : Fin (16 + 56 * m))
    (hb : in1335_blk u.val = in1335_blk v.val)
    (hF : (in1335_lab u.val, in1335_lab v.val) ∈ in1335_FL false)
    (f k : Sym2 (Fin (16 + 56 * m))) (hf : f ∈ (in1335_G m).edgeSet) (hk : k ∈ (in1335_G m).edgeSet)
    (nf : s(u, v) ≠ f) (nk : s(u, v) ≠ k) (hfk : f ≠ k)
    (x y : Fin (16 + 56 * m)) (xe : x ∈ s(u, v)) (xf : x ∈ f) (ye : y ∈ s(u, v)) (yk : y ∈ k) :
    in1335_colS m f ≠ in1335_colS m k := by
  rw [Sym2.mem_iff] at xe ye
  rcases xe with rfl | rfl <;> rcases ye with rfl | rfl
  · exact in1335_KV m hm f k hf hk hfk _ xf yk
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 yk
    exact in1335_KR1 m hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hf)
      ((SimpleGraph.mem_edgeSet _).1 hk) (fun h => nf (by rw [h]))
      (fun h => nk (by rw [h]; exact Sym2.eq_swap))
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 yk
    exact (in1335_KR1 m hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hk)
      ((SimpleGraph.mem_edgeSet _).1 hf) (fun h => nk (by rw [h]))
      (fun h => nf (by rw [h]; exact Sym2.eq_swap))).symm
  · exact in1335_KV m hm f k hf hk hfk _ xf yk

theorem in1335_colex (m : ℕ) (hm : 1 ≤ m) :
    ∃ col : (in1335_G m).lineGraph.Coloring (Fin 5),
      ∀ e ∈ in1335_R false m, simple_graph_edge_is_rich (in1335_G m) col e := by
  refine ⟨SimpleGraph.Coloring.mk (fun e => in1335_colS m e.1) ?_, ?_⟩
  · intro e f h
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h
    obtain ⟨hne, x, xe, xf⟩ := h
    exact in1335_KV m hm e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) x xe xf
  · intro e he f k af ak hfk
    rw [in1335_mem_R] at he
    obtain ⟨u, v, hev, hb, hF⟩ := he
    rw [SimpleGraph.lineGraph_adj_iff_exists] at af ak
    obtain ⟨nf, x, xe, xf⟩ := af
    obtain ⟨nk, y, ye, yk⟩ := ak
    rw [hev] at xe ye
    exact in1335_KR m hm u v hb hF f.1 k.1 f.2 k.2 (fun h => nf (Subtype.ext (hev.trans h)))
      (fun h => nk (Subtype.ext (hev.trans h))) (fun h => hfk (Subtype.ext h)) x y xe xf ye yk

theorem op309_girth6_near_extremal_bad_p3_forest :
  ∀ m : ℕ, 1 ≤ m →
  ∃ (G : SimpleGraph (Fin (16 + 56 * m))) (R S : Finset G.edgeSet),
    G.Connected ∧
    (∀ v, (G.neighborSet v).ncard = 3) ∧
    (6 : ℕ∞) ≤ G.egirth ∧
    op309_uncolored_almost_star_forest G R ∧
    (∀ v, (R.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ R, ¬ ∃ a b, e.1 = s(a,b) ∧
      (R.filter fun f => a ∈ f.1).card = 2 ∧
      (R.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : G.edgeSet, (∃ f, G.lineGraph.Adj e f) → ∃ f ∈ R, G.lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ R, v ∉ e.1).card = 1 + 20 * m ∧
    (∀ c : G.lineGraph.Coloring (Fin 5), ¬ ∀ e ∈ R, simple_graph_edge_is_rich G c e) ∧
    op309_uncolored_almost_star_forest G S ∧
    (∀ v, (S.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ S, ¬ ∃ a b, e.1 = s(a,b) ∧
      (S.filter fun f => a ∈ f.1).card = 2 ∧
      (S.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : G.edgeSet, (∃ f, G.lineGraph.Adj e f) → ∃ f ∈ S, G.lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ S, v ∉ e.1).card = 4 + 20 * m ∧
    ∃ c : G.lineGraph.Coloring (Fin 5), ∀ e ∈ S, simple_graph_edge_is_rich G c e := by
  intro m hm
  obtain ⟨f1, f2, f3, f4, f5⟩ := op309_girth6_splice_ring_p3_forest_properties true m hm
  obtain ⟨g1, g2, g3, g4, g5⟩ := op309_girth6_splice_ring_p3_forest_properties false m hm
  obtain ⟨k1, k2, k3⟩ := op309_girth6_splice_ring_graph_properties m hm
  exact ⟨in1335_G m, in1335_R true m, in1335_R false m, k1, k2,
    k3, f1, f2, f3, f4, f5, in1335_noncol m, g1, g2, g3, g4, g5, in1335_colex m hm⟩
