import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth9BlockRingGraphProperties
import AFTD.Kb.Tcs.Op309TripleStarForestProperties
import AFTD.Kb.Tcs.SimpleGraphIsRichNeighborColoring
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.Tcs.Op309Girth9ExampleGraphProperties
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest

/-!
# op309_girth9_block_ring_rich_coloring

Topic: graphs   Node: 18cfb70c8a63

Provenance: helper lemma. OP-309 girth-nine block-ring construction (experiment 42423, its edge colouring): helper for op309_girth9_acyclic_source_unbounded_switch_cost.

For every k, the k-block ring of the explicit 132-vertex girth-nine graph (copy j's vertex 36 joined to copy j+1's vertex 39 in place of the edge 36-39) has a proper five-colouring of its line graph, lifted from the base graph, in which every edge of the triple-star forest R is rich, so the colouring is rich-neighbour.
-/

set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000

def in1267_CT : ℕ := 232393660599430572681724170620904006347697980114613523413201167604734886184128245715104673436736421550027862712915817389102516414817997725540616505621480784916475331682681555522245511621102108155770037473598857813131889599629076205983529187847735747445884396952528496523998254892656160826400783142915145115980654043116230652115027805566291739105765551112913

def in1267_ct (a i : ℕ) : ℕ := (in1267_CT >>> (3 * (3 * a + i))) % 8

def in1267_cab (a b : ℕ) : ℕ :=
  if b = in1267_nb a 0 then in1267_ct a 0
  else if b = in1267_nb a 1 then in1267_ct a 1 else in1267_ct a 2

def in1267_col (a b : ℕ) : ℕ := in1267_cab (min a b) (max a b) % 5

theorem in1267_col_comm (a b : ℕ) : in1267_col a b = in1267_col b a := by
  unfold in1267_col
  rw [min_comm, max_comm]

theorem in1267_col_proper : ∀ a, a < 132 → ∀ i, i < 3 → ∀ j, j < 3 → i ≠ j →
    in1267_col a (in1267_nb a i) ≠ in1267_col a (in1267_nb a j) := by
  decide +kernel

theorem in1267_col_rich : ∀ x, x < 132 → x % 3 ≠ 0 → ∀ i, i < 3 → ∀ j, j < 3 →
    in1267_nb x i ≠ 3 * (x / 3) → in1267_nb (3 * (x / 3)) j ≠ x →
    in1267_col x (in1267_nb x i) ≠ in1267_col (3 * (x / 3)) (in1267_nb (3 * (x / 3)) j) := by
  decide +kernel

theorem in1267_nb_ex {a y : ℕ} (h : y = in1267_nb a 0 ∨ y = in1267_nb a 1 ∨ y = in1267_nb a 2) :
    ∃ i, i < 3 ∧ y = in1267_nb a i := by
  rcases h with h | h | h
  · exact ⟨0, by norm_num, h⟩
  · exact ⟨1, by norm_num, h⟩
  · exact ⟨2, by norm_num, h⟩

theorem op309_girth9_block_ring_rich_coloring (k : ℕ)
    (G : SimpleGraph (Fin (132 * k))) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin (132 * k), G.Adj u v ↔
      let outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]
      let base : ℕ → ℕ → Prop := fun a b =>
        (a ≠ b ∧ a / 3 = b / 3 ∧ (a % 3 = 0 ∨ b % 3 = 0)) ∨ (a, b) ∈ outside ∨ (b, a) ∈ outside
      (u.val / 132 = v.val / 132 ∧ base (u.val % 132) (v.val % 132) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (R : Finset G.edgeSet)
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0)) :
    ∃ c : G.lineGraph.Coloring (Fin 5),
      simple_graph_is_rich_neighbor_coloring G c ∧ ∀ e ∈ R, simple_graph_edge_is_rich G c e := by
  have hA := in1267_ring_hA k G hG
  have hhom := in1267_ring_hom k G hA
  have hinj := in1267_ring_inj k G hA
  have hm : ∀ v : Fin (132 * k), v.val % 132 < 132 := fun v => Nat.mod_lt _ (by norm_num)
  let f : Fin (132 * k) → Fin (132 * k) → Fin 5 := fun u w =>
    ⟨in1267_col (u.val % 132) (w.val % 132), Nat.mod_lt _ (by norm_num)⟩
  have hf : ∀ u w, f u w = f w u := fun u w => Fin.ext (in1267_col_comm _ _)
  let col : G.edgeSet → Fin 5 := fun e => Sym2.lift ⟨f, hf⟩ e.1
  have hcol : ∀ (e : G.edgeSet) (v y : Fin (132 * k)), e.1 = s(v, y) →
      (col e).val = in1267_col (v.val % 132) (y.val % 132) := by
    intro e v y h
    simp only [col, h, Sym2.lift_mk, f]
  have hat : ∀ (e : G.edgeSet) (v : Fin (132 * k)), v ∈ e.1 → ∃ y, e.1 = s(v, y) ∧ G.Adj v y := by
    intro e v hv
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hv
    refine ⟨y, hy, ?_⟩
    have h2 := e.2
    rw [hy] at h2
    exact (SimpleGraph.mem_edgeSet G).1 h2
  have hdist : ∀ (v y1 y2 : Fin (132 * k)), G.Adj v y1 → G.Adj v y2 → y1 ≠ y2 →
      in1267_col (v.val % 132) (y1.val % 132) ≠ in1267_col (v.val % 132) (y2.val % 132) := by
    intro v y1 y2 h1 h2 hne
    obtain ⟨i, hi, e1⟩ := in1267_nb_ex (hhom v y1 h1)
    obtain ⟨j, hj, e2⟩ := in1267_nb_ex (hhom v y2 h2)
    have hij : i ≠ j := by
      rintro rfl
      exact hne (hinj v y1 y2 h1 h2 (e1.trans e2.symm))
    rw [e1, e2]
    exact in1267_col_proper _ (hm v) i hi j hj hij
  let c : G.lineGraph.Coloring (Fin 5) := SimpleGraph.Coloring.mk col (by
    intro e g hadj hc
    obtain ⟨hne, v, hve, hvg⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
    obtain ⟨y1, e1, h1⟩ := hat e v hve
    obtain ⟨y2, e2, h2⟩ := hat g v hvg
    have hy : y1 ≠ y2 := by
      rintro rfl
      exact hne (Subtype.ext (e1.trans e2.symm))
    exact hdist v y1 y2 h1 h2 hy (by rw [← hcol e v y1 e1, ← hcol g v y2 e2, hc]))
  have hcv : ∀ (e : G.edgeSet) (v y : Fin (132 * k)), e.1 = s(v, y) →
      (c e).val = in1267_col (v.val % 132) (y.val % 132) := hcol
  have hrich : ∀ e ∈ R, simple_graph_edge_is_rich G c e := by
    intro e he
    obtain ⟨x, cc, hx, hc, hxc⟩ := in1267_rep hR he
    have hxcadj : G.Adj x cc := by
      have h2 := e.2
      rw [hxc] at h2
      exact (SimpleGraph.mem_edgeSet G).1 h2
    have hpc : cc.val % 132 = 3 * (x.val % 132 / 3) := by omega
    have hpx : x.val % 132 % 3 ≠ 0 := by omega
    -- an edge f ≠ e through x (resp. cc) leaves along a neighbour other than cc (resp. x)
    have cross : ∀ (f g : G.edgeSet) (y1 y2 : Fin (132 * k)), f.1 = s(x, y1) → g.1 = s(cc, y2) →
        G.Adj x y1 → G.Adj cc y2 → e ≠ f → e ≠ g → (c f).val ≠ (c g).val := by
      intro f g y1 y2 ef eg a1 a2 nf ng
      have hy1 : y1 ≠ cc := by
        rintro rfl
        exact nf (Subtype.ext (hxc.trans ef.symm))
      have hy2 : y2 ≠ x := by
        rintro rfl
        exact ng (Subtype.ext (hxc.trans (eg.trans (Sym2.eq_swap)).symm))
      obtain ⟨i, hi, e1⟩ := in1267_nb_ex (hhom x y1 a1)
      obtain ⟨j, hj, e2⟩ := in1267_nb_ex (hhom cc y2 a2)
      have n1 : y1.val % 132 ≠ cc.val % 132 := fun h => hy1 (hinj x y1 cc a1 hxcadj h)
      have n2 : y2.val % 132 ≠ x.val % 132 := fun h => hy2 (hinj cc y2 x a2 hxcadj.symm h)
      rw [hcv f x y1 ef, hcv g cc y2 eg, e1, e2, hpc]
      rw [e1, hpc] at n1
      rw [e2, hpc] at n2
      exact in1267_col_rich _ (hm x) hpx i hi j hj n1 n2
    intro f g hf hg hfg hcfg
    obtain ⟨nf, v1, hv1e, hv1f⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hf
    obtain ⟨ng, v2, hv2e, hv2g⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hg
    rw [hxc] at hv1e hv2e
    obtain ⟨y1, ef, a1⟩ := hat f v1 hv1f
    obtain ⟨y2, eg, a2⟩ := hat g v2 hv2g
    have hcfg' : (c f).val = (c g).val := congrArg Fin.val hcfg
    rcases Sym2.mem_iff.1 hv1e with h1 | h1 <;> rcases Sym2.mem_iff.1 hv2e with h2 | h2 <;>
      rw [h1] at ef a1 <;> rw [h2] at eg a2
    · have hy : y1 ≠ y2 := by
        rintro rfl
        exact hfg (Subtype.ext (ef.trans eg.symm))
      exact hdist x y1 y2 a1 a2 hy (by rw [← hcv f x y1 ef, ← hcv g x y2 eg]; exact hcfg')
    · exact cross f g y1 y2 ef eg a1 a2 nf ng hcfg'
    · exact cross g f y2 y1 eg ef a2 a1 ng nf hcfg'.symm
    · have hy : y1 ≠ y2 := by
        rintro rfl
        exact hfg (Subtype.ext (ef.trans eg.symm))
      exact hdist cc y1 y2 a1 a2 hy (by rw [← hcv f cc y1 ef, ← hcv g cc y2 eg]; exact hcfg')
  have hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b := by
    intro a b hab h3 h0
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [hA]
    refine Or.inl ⟨by omega, ?_, by omega, by omega⟩
    exact in1267_blk_fwd _ (hm a) _ (hm b) ⟨by omega, by omega, by omega⟩
  have hdom := (op309_triple_star_forest_properties (132 * k) ⟨44 * k, by ring⟩ G hstar R hR).2.2.2
  refine ⟨c, ?_, hrich⟩
  intro e _
  obtain ⟨g, hgR, hadj⟩ := hdom e
  exact ⟨g, hadj, hrich g hgR⟩
