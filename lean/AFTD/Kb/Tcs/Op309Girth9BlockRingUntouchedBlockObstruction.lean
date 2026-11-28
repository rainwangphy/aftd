import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth9BlockRingGraphProperties
import AFTD.Kb.Tcs.Op309TripleStarForestDegrees
import AFTD.Kb.Tcs.Op309PaddedAlmostStarPortGraphValid
import AFTD.Kb.Tcs.Op309SourceForestOddCycleKernel
import AFTD.Kb.Tcs.Op309PaddedBoundaryPort
import AFTD.Kb.Tcs.Op309Girth9ExampleGraphProperties
import AFTD.Kb.Tcs.Op309TripleStarForestProperties

/-!
# op309_girth9_block_ring_untouched_block_obstruction

Topic: graphs   Node: 61c0e585450c

Provenance: helper lemma. OP-309 girth-nine block-ring construction (experiments 42423, 44442): helper for op309_girth9_acyclic_source_unbounded_switch_cost, the per-block switch-cost obstruction.

In the k-block ring of the explicit 132-vertex girth-nine graph with its triple-star forest R, any valid padded port quotient Q, q that keeps the base pairing of every P3 of one block j (each listed pair of port edges gets one label) has no proper five-colouring: block j still carries the base quotient's K3-join-C5.
-/

theorem in1267_ring_adj_intra {k : ℕ} {G : SimpleGraph (Fin (132 * k))}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    {j a b : ℕ} (hj : j < k) (ha : a < 132) (hb : b < 132)
    (hnb : b = in1267_nb a 0 ∨ b = in1267_nb a 1 ∨ b = in1267_nb a 2)
    (hx1 : ¬ (a = 36 ∧ b = 39)) (hx2 : ¬ (a = 39 ∧ b = 36)) :
    G.Adj (in1267_mk k j a (in1267_lt hj ha)) (in1267_mk k j b (in1267_lt hj hb)) := by
  rw [hA]
  left
  simp only [in1267_mk]
  have e1 : (132 * j + a) % 132 = a := by omega
  have e2 : (132 * j + a) / 132 = j := by omega
  have e3 : (132 * j + b) % 132 = b := by omega
  have e4 : (132 * j + b) / 132 = j := by omega
  rw [e1, e2, e3, e4]
  exact ⟨rfl, hnb, hx1, hx2⟩

theorem in1267_notR {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset G.edgeSet}
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin n, e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    {e : G.edgeSet} {u w : Fin n} (he : e.1 = s(u, w)) (h : u.val / 3 ≠ w.val / 3) : e ∉ R := by
  intro hm
  obtain ⟨x, c, hx, hc, hxc⟩ := in1267_rep hR hm
  rw [he] at hxc
  rcases Sym2.eq_iff.1 hxc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem in1267_edge_ne {n : ℕ} {G : SimpleGraph (Fin n)} {e f : G.edgeSet} {u w u' w' : Fin n}
    (he : e.1 = s(u, w)) (hf : f.1 = s(u', w')) (h1 : ¬ (u.val = u'.val ∧ w.val = w'.val))
    (h2 : ¬ (u.val = w'.val ∧ w.val = u'.val)) : e ≠ f := by
  intro h
  rw [h, hf] at he
  rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩
  · exact h1 ⟨(congrArg Fin.val a).symm, (congrArg Fin.val b).symm⟩
  · exact h2 ⟨(congrArg Fin.val b).symm, (congrArg Fin.val a).symm⟩

theorem in1267_nodup3 {n : ℕ} {u v w : Fin n} (h1 : u.val ≠ v.val) (h2 : u.val ≠ w.val)
    (h3 : v.val ≠ w.val) : [u, v, w].Nodup := by
  have h1' : u ≠ v := fun h => h1 (congrArg Fin.val h)
  have h2' : u ≠ w := fun h => h2 (congrArg Fin.val h)
  have h3' : v ≠ w := fun h => h3 (congrArg Fin.val h)
  simp [h1', h2', h3']

theorem in1267_tri {k : ℕ} {G : SimpleGraph (Fin (132 * k))} [DecidableRel G.Adj]
    {R : Finset G.edgeSet} {A : Type*} {Q : SimpleGraph A}
    {q : Sum G.edgeSet (Fin (132 * k) × Fin 3) → A}
    (hvalid : op309_padded_almost_star_port_graph_valid G R Q q)
    (hdeg : ∀ v : Fin (132 * k), (R.filter fun e => v ∈ e.1).card = if v.val % 3 = 0 then 2 else 1)
    (hsel : ∀ u w : Fin (132 * k), u.val ≠ w.val → u.val / 3 = w.val / 3 →
      (u.val % 3 = 0 ∨ w.val % 3 = 0) → s(u, w) ∈ R.image Subtype.val)
    {a b c : Fin (132 * k)} (habc : [a, b, c].Nodup) (hb : b.val % 3 = 0) (ha : a.val % 3 ≠ 0)
    (hc : c.val % 3 ≠ 0) (h3a : a.val / 3 = b.val / 3) (h3c : c.val / 3 = b.val / 3)
    (hab : a.val ≠ b.val) (hcb : c.val ≠ b.val)
    (ea ea' eb ec ec' : G.edgeSet)
    (pa : ea ∉ R ∧ a ∈ ea.1) (pa' : ea' ∉ R ∧ a ∈ ea'.1) (hne : ea ≠ ea')
    (pb : eb ∉ R ∧ b ∈ eb.1) (pc : ec ∉ R ∧ c ∈ ec.1) (pc' : ec' ∉ R ∧ c ∈ ec'.1)
    (hne' : ec ≠ ec') :
    Q.Adj (q (.inl eb)) (q (.inl ea)) ∧ Q.Adj (q (.inl eb)) (q (.inl ea')) ∧
      Q.Adj (q (.inl ea)) (q (.inl ea')) := by
  unfold op309_padded_almost_star_port_graph_valid at hvalid
  obtain ⟨-, h2, -, -⟩ := hvalid
  have hp := (h2 a b c habc (hsel a b hab h3a (Or.inr hb)) (hsel b c (Ne.symm hcb) h3c.symm (Or.inl hb))
    (by show (R.filter fun e => a ∈ e.1).card = 1; rw [hdeg, if_neg ha])
    (by show (R.filter fun e => b ∈ e.1).card = 2; rw [hdeg, if_pos hb])
    (by show (R.filter fun e => c ∈ e.1).card = 1; rw [hdeg, if_neg hc])
    (.inl ea) (.inl ea') (.inl eb) (.inl ec) (.inl ec') pa pa'
    (fun h => hne (Sum.inl_injective h)) pb pc pc' (fun h => hne' (Sum.inl_injective h))).2
  have h1 := List.pairwise_cons.1 hp
  have h3 := List.pairwise_cons.1 h1.2
  exact ⟨h1.1 _ (by simp), h1.1 _ (by simp), h3.1 _ (by simp)⟩

theorem op309_girth9_block_ring_untouched_block_obstruction (k : ℕ)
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
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    {A : Type*} (Q : SimpleGraph A) (q : Sum G.edgeSet (Fin (132 * k) × Fin 3) → A)
    (hvalid : op309_padded_almost_star_port_graph_valid G R Q q)
    (j : ℕ) (hj : j < k)
    (hpair : let pairs : List (ℕ × ℕ × ℕ × ℕ) := [(1,6,2,10), (1,67,2,91), (4,29,5,23), (4,88,5,71), (7,21,8,30), (7,65,8,125), (2,10,11,13), (10,116,11,113), (11,13,14,16), (13,79,14,85), (14,16,17,18), (16,106,17,115), (19,28,20,22), (19,124,20,38), (20,22,5,23), (22,46,23,110), (25,94,26,104), (25,97,26,89), (19,28,4,29), (28,112,29,62), (3,31,32,35), (9,31,24,32), (0,34,32,35), (27,34,15,35), (12,37,38,88), (37,53,20,38), (40,61,41,44), (40,71,41,116), (43,62,44,73), (43,103,41,44), (22,46,47,95), (46,80,47,118), (49,77,50,92), (49,115,50,98), (52,124,53,104), (52,128,37,53), (55,103,56,113), (55,119,56,64), (58,89,59,76), (58,127,59,67), (40,61,29,62), (61,128,43,62), (56,64,7,65), (64,100,65,85), (1,67,68,109), (59,67,68,131), (70,80,5,71), (70,122,40,71), (44,73,74,119), (73,121,74,131), (59,76,49,77), (76,94,77,79), (13,79,70,80), (77,79,46,80), (82,97,83,127), (82,110,83,91), (14,85,86,122), (65,85,86,92), (4,88,58,89), (38,88,26,89), (2,91,50,92), (83,91,86,92), (25,94,47,95), (76,94,95,109), (25,97,50,98), (82,97,98,107), (64,100,101,125), (100,130,101,118), (43,103,26,104), (55,103,53,104), (16,106,98,107), (106,121,107,112), (68,109,23,110), (95,109,82,110), (28,112,11,113), (107,112,56,113), (17,115,10,116), (49,115,41,116), (47,118,74,119), (101,118,55,119), (73,121,86,122), (106,121,70,122), (19,124,8,125), (52,124,101,125), (58,127,61,128), (83,127,52,128), (33,130,68,131), (100,130,74,131)]
      ∀ t ∈ pairs, ∀ e e' : G.edgeSet, ∀ u w u' w' : Fin (132 * k),
        e.1 = s(u, w) → e'.1 = s(u', w') → u.val = 132 * j + t.1 → w.val = 132 * j + t.2.1 →
        u'.val = 132 * j + t.2.2.1 → w'.val = 132 * j + t.2.2.2 → q (.inl e) = q (.inl e')) :
    IsEmpty (Q.Coloring (Fin 5)) := by
  dsimp only at hpair
  have hA := in1267_ring_hA k G hG
  have hm : ∀ v : Fin (132 * k), v.val % 132 < 132 := fun v => Nat.mod_lt _ (by norm_num)
  have hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b := by
    intro a b hab h3 h0
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [hA]
    refine Or.inl ⟨by omega, ?_, by omega, by omega⟩
    exact in1267_blk_fwd _ (hm a) _ (hm b) ⟨by omega, by omega, by omega⟩
  have hdeg := op309_triple_star_forest_degrees (132 * k) ⟨44 * k, by ring⟩ G hstar R hR
  have hsel : ∀ u w : Fin (132 * k), u.val ≠ w.val → u.val / 3 = w.val / 3 →
      (u.val % 3 = 0 ∨ w.val % 3 = 0) → s(u, w) ∈ R.image Subtype.val := by
    intro u w hne h3 h0
    have hne' : u ≠ w := fun h => hne (congrArg Fin.val h)
    exact Finset.mem_image.2 ⟨⟨s(u, w), hstar u w hne' h3 h0⟩, (hR _).2 ⟨u, w, rfl, hne', h3, h0⟩, rfl⟩
  obtain ⟨E_0_34, hE_0_34⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 0 (in1267_lt hj (by norm_num))), (in1267_mk k j 34 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_1_6, hE_1_6⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 1 (in1267_lt hj (by norm_num))), (in1267_mk k j 6 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_1_67, hE_1_67⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 1 (in1267_lt hj (by norm_num))), (in1267_mk k j 67 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_2_10, hE_2_10⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 2 (in1267_lt hj (by norm_num))), (in1267_mk k j 10 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_2_91, hE_2_91⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 2 (in1267_lt hj (by norm_num))), (in1267_mk k j 91 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_3_31, hE_3_31⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 3 (in1267_lt hj (by norm_num))), (in1267_mk k j 31 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_4_29, hE_4_29⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 4 (in1267_lt hj (by norm_num))), (in1267_mk k j 29 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_4_88, hE_4_88⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 4 (in1267_lt hj (by norm_num))), (in1267_mk k j 88 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_5_23, hE_5_23⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 5 (in1267_lt hj (by norm_num))), (in1267_mk k j 23 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_5_71, hE_5_71⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 5 (in1267_lt hj (by norm_num))), (in1267_mk k j 71 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_7_21, hE_7_21⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 7 (in1267_lt hj (by norm_num))), (in1267_mk k j 21 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_7_65, hE_7_65⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 7 (in1267_lt hj (by norm_num))), (in1267_mk k j 65 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_8_30, hE_8_30⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 8 (in1267_lt hj (by norm_num))), (in1267_mk k j 30 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_8_125, hE_8_125⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 8 (in1267_lt hj (by norm_num))), (in1267_mk k j 125 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_9_31, hE_9_31⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 9 (in1267_lt hj (by norm_num))), (in1267_mk k j 31 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_10_116, hE_10_116⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 10 (in1267_lt hj (by norm_num))), (in1267_mk k j 116 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_11_13, hE_11_13⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 11 (in1267_lt hj (by norm_num))), (in1267_mk k j 13 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_11_113, hE_11_113⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 11 (in1267_lt hj (by norm_num))), (in1267_mk k j 113 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_12_37, hE_12_37⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 12 (in1267_lt hj (by norm_num))), (in1267_mk k j 37 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_13_79, hE_13_79⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 13 (in1267_lt hj (by norm_num))), (in1267_mk k j 79 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_14_16, hE_14_16⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 14 (in1267_lt hj (by norm_num))), (in1267_mk k j 16 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_14_85, hE_14_85⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 14 (in1267_lt hj (by norm_num))), (in1267_mk k j 85 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_15_35, hE_15_35⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 15 (in1267_lt hj (by norm_num))), (in1267_mk k j 35 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_16_106, hE_16_106⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 16 (in1267_lt hj (by norm_num))), (in1267_mk k j 106 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_17_18, hE_17_18⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 17 (in1267_lt hj (by norm_num))), (in1267_mk k j 18 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_17_115, hE_17_115⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 17 (in1267_lt hj (by norm_num))), (in1267_mk k j 115 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_19_28, hE_19_28⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 19 (in1267_lt hj (by norm_num))), (in1267_mk k j 28 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_19_124, hE_19_124⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 19 (in1267_lt hj (by norm_num))), (in1267_mk k j 124 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_20_22, hE_20_22⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 20 (in1267_lt hj (by norm_num))), (in1267_mk k j 22 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_20_38, hE_20_38⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 20 (in1267_lt hj (by norm_num))), (in1267_mk k j 38 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_22_46, hE_22_46⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 22 (in1267_lt hj (by norm_num))), (in1267_mk k j 46 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_23_110, hE_23_110⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 23 (in1267_lt hj (by norm_num))), (in1267_mk k j 110 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_24_32, hE_24_32⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 24 (in1267_lt hj (by norm_num))), (in1267_mk k j 32 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_25_94, hE_25_94⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 25 (in1267_lt hj (by norm_num))), (in1267_mk k j 94 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_25_97, hE_25_97⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 25 (in1267_lt hj (by norm_num))), (in1267_mk k j 97 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_26_89, hE_26_89⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 26 (in1267_lt hj (by norm_num))), (in1267_mk k j 89 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_26_104, hE_26_104⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 26 (in1267_lt hj (by norm_num))), (in1267_mk k j 104 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_27_34, hE_27_34⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 27 (in1267_lt hj (by norm_num))), (in1267_mk k j 34 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_28_112, hE_28_112⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 28 (in1267_lt hj (by norm_num))), (in1267_mk k j 112 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_29_62, hE_29_62⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 29 (in1267_lt hj (by norm_num))), (in1267_mk k j 62 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_32_35, hE_32_35⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 32 (in1267_lt hj (by norm_num))), (in1267_mk k j 35 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_33_130, hE_33_130⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 33 (in1267_lt hj (by norm_num))), (in1267_mk k j 130 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_38_88, hE_38_88⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 38 (in1267_lt hj (by norm_num))), (in1267_mk k j 88 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_40_61, hE_40_61⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 40 (in1267_lt hj (by norm_num))), (in1267_mk k j 61 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_40_71, hE_40_71⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 40 (in1267_lt hj (by norm_num))), (in1267_mk k j 71 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_41_44, hE_41_44⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 41 (in1267_lt hj (by norm_num))), (in1267_mk k j 44 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_41_116, hE_41_116⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 41 (in1267_lt hj (by norm_num))), (in1267_mk k j 116 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_43_62, hE_43_62⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 43 (in1267_lt hj (by norm_num))), (in1267_mk k j 62 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_43_103, hE_43_103⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 43 (in1267_lt hj (by norm_num))), (in1267_mk k j 103 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_44_73, hE_44_73⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 44 (in1267_lt hj (by norm_num))), (in1267_mk k j 73 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_46_80, hE_46_80⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 46 (in1267_lt hj (by norm_num))), (in1267_mk k j 80 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_47_95, hE_47_95⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 47 (in1267_lt hj (by norm_num))), (in1267_mk k j 95 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_47_118, hE_47_118⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 47 (in1267_lt hj (by norm_num))), (in1267_mk k j 118 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_49_77, hE_49_77⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 49 (in1267_lt hj (by norm_num))), (in1267_mk k j 77 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_49_115, hE_49_115⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 49 (in1267_lt hj (by norm_num))), (in1267_mk k j 115 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_50_92, hE_50_92⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 50 (in1267_lt hj (by norm_num))), (in1267_mk k j 92 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_50_98, hE_50_98⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 50 (in1267_lt hj (by norm_num))), (in1267_mk k j 98 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_52_124, hE_52_124⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 52 (in1267_lt hj (by norm_num))), (in1267_mk k j 124 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_53_104, hE_53_104⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 53 (in1267_lt hj (by norm_num))), (in1267_mk k j 104 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_55_103, hE_55_103⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 55 (in1267_lt hj (by norm_num))), (in1267_mk k j 103 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_55_119, hE_55_119⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 55 (in1267_lt hj (by norm_num))), (in1267_mk k j 119 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_56_64, hE_56_64⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 56 (in1267_lt hj (by norm_num))), (in1267_mk k j 64 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_56_113, hE_56_113⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 56 (in1267_lt hj (by norm_num))), (in1267_mk k j 113 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_58_89, hE_58_89⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 58 (in1267_lt hj (by norm_num))), (in1267_mk k j 89 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_58_127, hE_58_127⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 58 (in1267_lt hj (by norm_num))), (in1267_mk k j 127 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_59_67, hE_59_67⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 59 (in1267_lt hj (by norm_num))), (in1267_mk k j 67 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_59_76, hE_59_76⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 59 (in1267_lt hj (by norm_num))), (in1267_mk k j 76 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_61_128, hE_61_128⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 61 (in1267_lt hj (by norm_num))), (in1267_mk k j 128 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_64_100, hE_64_100⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 64 (in1267_lt hj (by norm_num))), (in1267_mk k j 100 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_65_85, hE_65_85⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 65 (in1267_lt hj (by norm_num))), (in1267_mk k j 85 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_68_109, hE_68_109⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 68 (in1267_lt hj (by norm_num))), (in1267_mk k j 109 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_68_131, hE_68_131⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 68 (in1267_lt hj (by norm_num))), (in1267_mk k j 131 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_70_80, hE_70_80⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 70 (in1267_lt hj (by norm_num))), (in1267_mk k j 80 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_70_122, hE_70_122⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 70 (in1267_lt hj (by norm_num))), (in1267_mk k j 122 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_73_121, hE_73_121⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 73 (in1267_lt hj (by norm_num))), (in1267_mk k j 121 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_74_119, hE_74_119⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 74 (in1267_lt hj (by norm_num))), (in1267_mk k j 119 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_74_131, hE_74_131⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 74 (in1267_lt hj (by norm_num))), (in1267_mk k j 131 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_76_94, hE_76_94⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 76 (in1267_lt hj (by norm_num))), (in1267_mk k j 94 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_77_79, hE_77_79⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 77 (in1267_lt hj (by norm_num))), (in1267_mk k j 79 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_82_110, hE_82_110⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 82 (in1267_lt hj (by norm_num))), (in1267_mk k j 110 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_83_91, hE_83_91⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 83 (in1267_lt hj (by norm_num))), (in1267_mk k j 91 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_86_92, hE_86_92⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 86 (in1267_lt hj (by norm_num))), (in1267_mk k j 92 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_86_122, hE_86_122⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 86 (in1267_lt hj (by norm_num))), (in1267_mk k j 122 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_95_109, hE_95_109⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 95 (in1267_lt hj (by norm_num))), (in1267_mk k j 109 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_100_130, hE_100_130⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 100 (in1267_lt hj (by norm_num))), (in1267_mk k j 130 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_101_118, hE_101_118⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 101 (in1267_lt hj (by norm_num))), (in1267_mk k j 118 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_101_125, hE_101_125⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 101 (in1267_lt hj (by norm_num))), (in1267_mk k j 125 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_106_121, hE_106_121⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 106 (in1267_lt hj (by norm_num))), (in1267_mk k j 121 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  obtain ⟨E_107_112, hE_107_112⟩ : ∃ e : G.edgeSet, e.1 = s((in1267_mk k j 107 (in1267_lt hj (by norm_num))), (in1267_mk k j 112 (in1267_lt hj (by norm_num)))) :=
    ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 (in1267_ring_adj_intra hA hj (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide))⟩, rfl⟩
  have q_E_1_6 : q (.inl E_1_6) = q (.inl E_1_6) := rfl
  have q_E_2_10 : q (.inl E_2_10) = q (.inl E_1_6) := (hpair (1,6,2,10) (by decide) E_1_6 E_2_10 _ _ _ _ hE_1_6 hE_2_10 rfl rfl rfl rfl).symm.trans q_E_1_6
  have q_E_11_13 : q (.inl E_11_13) = q (.inl E_1_6) := (hpair (2,10,11,13) (by decide) E_2_10 E_11_13 _ _ _ _ hE_2_10 hE_11_13 rfl rfl rfl rfl).symm.trans q_E_2_10
  have q_E_14_16 : q (.inl E_14_16) = q (.inl E_1_6) := (hpair (11,13,14,16) (by decide) E_11_13 E_14_16 _ _ _ _ hE_11_13 hE_14_16 rfl rfl rfl rfl).symm.trans q_E_11_13
  have q_E_17_18 : q (.inl E_17_18) = q (.inl E_1_6) := (hpair (14,16,17,18) (by decide) E_14_16 E_17_18 _ _ _ _ hE_14_16 hE_17_18 rfl rfl rfl rfl).symm.trans q_E_14_16
  have q_E_1_67 : q (.inl E_1_67) = q (.inl E_1_67) := rfl
  have q_E_2_91 : q (.inl E_2_91) = q (.inl E_1_67) := (hpair (1,67,2,91) (by decide) E_1_67 E_2_91 _ _ _ _ hE_1_67 hE_2_91 rfl rfl rfl rfl).symm.trans q_E_1_67
  have q_E_68_109 : q (.inl E_68_109) = q (.inl E_1_67) := (hpair (1,67,68,109) (by decide) E_1_67 E_68_109 _ _ _ _ hE_1_67 hE_68_109 rfl rfl rfl rfl).symm.trans q_E_1_67
  have q_E_50_92 : q (.inl E_50_92) = q (.inl E_1_67) := (hpair (2,91,50,92) (by decide) E_2_91 E_50_92 _ _ _ _ hE_2_91 hE_50_92 rfl rfl rfl rfl).symm.trans q_E_2_91
  have q_E_23_110 : q (.inl E_23_110) = q (.inl E_1_67) := (hpair (68,109,23,110) (by decide) E_68_109 E_23_110 _ _ _ _ hE_68_109 hE_23_110 rfl rfl rfl rfl).symm.trans q_E_68_109
  have q_E_49_77 : q (.inl E_49_77) = q (.inl E_1_67) := (hpair (49,77,50,92) (by decide) E_49_77 E_50_92 _ _ _ _ hE_49_77 hE_50_92 rfl rfl rfl rfl).trans q_E_50_92
  have q_E_22_46 : q (.inl E_22_46) = q (.inl E_1_67) := (hpair (22,46,23,110) (by decide) E_22_46 E_23_110 _ _ _ _ hE_22_46 hE_23_110 rfl rfl rfl rfl).trans q_E_23_110
  have q_E_59_76 : q (.inl E_59_76) = q (.inl E_1_67) := (hpair (59,76,49,77) (by decide) E_59_76 E_49_77 _ _ _ _ hE_59_76 hE_49_77 rfl rfl rfl rfl).trans q_E_49_77
  have q_E_47_95 : q (.inl E_47_95) = q (.inl E_1_67) := (hpair (22,46,47,95) (by decide) E_22_46 E_47_95 _ _ _ _ hE_22_46 hE_47_95 rfl rfl rfl rfl).symm.trans q_E_22_46
  have q_E_58_89 : q (.inl E_58_89) = q (.inl E_1_67) := (hpair (58,89,59,76) (by decide) E_58_89 E_59_76 _ _ _ _ hE_58_89 hE_59_76 rfl rfl rfl rfl).trans q_E_59_76
  have q_E_25_94 : q (.inl E_25_94) = q (.inl E_1_67) := (hpair (25,94,47,95) (by decide) E_25_94 E_47_95 _ _ _ _ hE_25_94 hE_47_95 rfl rfl rfl rfl).trans q_E_47_95
  have q_E_4_88 : q (.inl E_4_88) = q (.inl E_1_67) := (hpair (4,88,58,89) (by decide) E_4_88 E_58_89 _ _ _ _ hE_4_88 hE_58_89 rfl rfl rfl rfl).trans q_E_58_89
  have q_E_26_104 : q (.inl E_26_104) = q (.inl E_1_67) := (hpair (25,94,26,104) (by decide) E_25_94 E_26_104 _ _ _ _ hE_25_94 hE_26_104 rfl rfl rfl rfl).symm.trans q_E_25_94
  have q_E_5_71 : q (.inl E_5_71) = q (.inl E_1_67) := (hpair (4,88,5,71) (by decide) E_4_88 E_5_71 _ _ _ _ hE_4_88 hE_5_71 rfl rfl rfl rfl).symm.trans q_E_4_88
  have q_E_43_103 : q (.inl E_43_103) = q (.inl E_1_67) := (hpair (43,103,26,104) (by decide) E_43_103 E_26_104 _ _ _ _ hE_43_103 hE_26_104 rfl rfl rfl rfl).trans q_E_26_104
  have q_E_70_80 : q (.inl E_70_80) = q (.inl E_1_67) := (hpair (70,80,5,71) (by decide) E_70_80 E_5_71 _ _ _ _ hE_70_80 hE_5_71 rfl rfl rfl rfl).trans q_E_5_71
  have q_E_41_44 : q (.inl E_41_44) = q (.inl E_1_67) := (hpair (43,103,41,44) (by decide) E_43_103 E_41_44 _ _ _ _ hE_43_103 hE_41_44 rfl rfl rfl rfl).symm.trans q_E_43_103
  have q_E_13_79 : q (.inl E_13_79) = q (.inl E_1_67) := (hpair (13,79,70,80) (by decide) E_13_79 E_70_80 _ _ _ _ hE_13_79 hE_70_80 rfl rfl rfl rfl).trans q_E_70_80
  have q_E_40_61 : q (.inl E_40_61) = q (.inl E_1_67) := (hpair (40,61,41,44) (by decide) E_40_61 E_41_44 _ _ _ _ hE_40_61 hE_41_44 rfl rfl rfl rfl).trans q_E_41_44
  have q_E_14_85 : q (.inl E_14_85) = q (.inl E_1_67) := (hpair (13,79,14,85) (by decide) E_13_79 E_14_85 _ _ _ _ hE_13_79 hE_14_85 rfl rfl rfl rfl).symm.trans q_E_13_79
  have q_E_29_62 : q (.inl E_29_62) = q (.inl E_1_67) := (hpair (40,61,29,62) (by decide) E_40_61 E_29_62 _ _ _ _ hE_40_61 hE_29_62 rfl rfl rfl rfl).symm.trans q_E_40_61
  have q_E_86_122 : q (.inl E_86_122) = q (.inl E_1_67) := (hpair (14,85,86,122) (by decide) E_14_85 E_86_122 _ _ _ _ hE_14_85 hE_86_122 rfl rfl rfl rfl).symm.trans q_E_14_85
  have q_E_28_112 : q (.inl E_28_112) = q (.inl E_1_67) := (hpair (28,112,29,62) (by decide) E_28_112 E_29_62 _ _ _ _ hE_28_112 hE_29_62 rfl rfl rfl rfl).trans q_E_29_62
  have q_E_73_121 : q (.inl E_73_121) = q (.inl E_1_67) := (hpair (73,121,86,122) (by decide) E_73_121 E_86_122 _ _ _ _ hE_73_121 hE_86_122 rfl rfl rfl rfl).trans q_E_86_122
  have q_E_11_113 : q (.inl E_11_113) = q (.inl E_1_67) := (hpair (28,112,11,113) (by decide) E_28_112 E_11_113 _ _ _ _ hE_28_112 hE_11_113 rfl rfl rfl rfl).symm.trans q_E_28_112
  have q_E_74_131 : q (.inl E_74_131) = q (.inl E_1_67) := (hpair (73,121,74,131) (by decide) E_73_121 E_74_131 _ _ _ _ hE_73_121 hE_74_131 rfl rfl rfl rfl).symm.trans q_E_73_121
  have q_E_10_116 : q (.inl E_10_116) = q (.inl E_1_67) := (hpair (10,116,11,113) (by decide) E_10_116 E_11_113 _ _ _ _ hE_10_116 hE_11_113 rfl rfl rfl rfl).trans q_E_11_113
  have q_E_100_130 : q (.inl E_100_130) = q (.inl E_1_67) := (hpair (100,130,74,131) (by decide) E_100_130 E_74_131 _ _ _ _ hE_100_130 hE_74_131 rfl rfl rfl rfl).trans q_E_74_131
  have q_E_17_115 : q (.inl E_17_115) = q (.inl E_1_67) := (hpair (17,115,10,116) (by decide) E_17_115 E_10_116 _ _ _ _ hE_17_115 hE_10_116 rfl rfl rfl rfl).trans q_E_10_116
  have q_E_101_118 : q (.inl E_101_118) = q (.inl E_1_67) := (hpair (100,130,101,118) (by decide) E_100_130 E_101_118 _ _ _ _ hE_100_130 hE_101_118 rfl rfl rfl rfl).symm.trans q_E_100_130
  have q_E_16_106 : q (.inl E_16_106) = q (.inl E_1_67) := (hpair (16,106,17,115) (by decide) E_16_106 E_17_115 _ _ _ _ hE_16_106 hE_17_115 rfl rfl rfl rfl).trans q_E_17_115
  have q_E_55_119 : q (.inl E_55_119) = q (.inl E_1_67) := (hpair (101,118,55,119) (by decide) E_101_118 E_55_119 _ _ _ _ hE_101_118 hE_55_119 rfl rfl rfl rfl).symm.trans q_E_101_118
  have q_E_56_64 : q (.inl E_56_64) = q (.inl E_1_67) := (hpair (55,119,56,64) (by decide) E_55_119 E_56_64 _ _ _ _ hE_55_119 hE_56_64 rfl rfl rfl rfl).symm.trans q_E_55_119
  have q_E_7_65 : q (.inl E_7_65) = q (.inl E_1_67) := (hpair (56,64,7,65) (by decide) E_56_64 E_7_65 _ _ _ _ hE_56_64 hE_7_65 rfl rfl rfl rfl).symm.trans q_E_56_64
  have q_E_8_125 : q (.inl E_8_125) = q (.inl E_1_67) := (hpair (7,65,8,125) (by decide) E_7_65 E_8_125 _ _ _ _ hE_7_65 hE_8_125 rfl rfl rfl rfl).symm.trans q_E_7_65
  have q_E_19_124 : q (.inl E_19_124) = q (.inl E_1_67) := (hpair (19,124,8,125) (by decide) E_19_124 E_8_125 _ _ _ _ hE_19_124 hE_8_125 rfl rfl rfl rfl).trans q_E_8_125
  have q_E_0_34 : q (.inl E_0_34) = q (.inl E_0_34) := rfl
  have q_E_32_35 : q (.inl E_32_35) = q (.inl E_0_34) := (hpair (0,34,32,35) (by decide) E_0_34 E_32_35 _ _ _ _ hE_0_34 hE_32_35 rfl rfl rfl rfl).symm.trans q_E_0_34
  have q_E_3_31 : q (.inl E_3_31) = q (.inl E_0_34) := (hpair (3,31,32,35) (by decide) E_3_31 E_32_35 _ _ _ _ hE_3_31 hE_32_35 rfl rfl rfl rfl).trans q_E_32_35
  have q_E_7_21 : q (.inl E_7_21) = q (.inl E_7_21) := rfl
  have q_E_8_30 : q (.inl E_8_30) = q (.inl E_7_21) := (hpair (7,21,8,30) (by decide) E_7_21 E_8_30 _ _ _ _ hE_7_21 hE_8_30 rfl rfl rfl rfl).symm.trans q_E_7_21
  have q_E_19_28 : q (.inl E_19_28) = q (.inl E_19_28) := rfl
  have q_E_20_22 : q (.inl E_20_22) = q (.inl E_19_28) := (hpair (19,28,20,22) (by decide) E_19_28 E_20_22 _ _ _ _ hE_19_28 hE_20_22 rfl rfl rfl rfl).symm.trans q_E_19_28
  have q_E_4_29 : q (.inl E_4_29) = q (.inl E_19_28) := (hpair (19,28,4,29) (by decide) E_19_28 E_4_29 _ _ _ _ hE_19_28 hE_4_29 rfl rfl rfl rfl).symm.trans q_E_19_28
  have q_E_15_35 : q (.inl E_15_35) = q (.inl E_15_35) := rfl
  have q_E_27_34 : q (.inl E_27_34) = q (.inl E_15_35) := (hpair (27,34,15,35) (by decide) E_27_34 E_15_35 _ _ _ _ hE_27_34 hE_15_35 rfl rfl rfl rfl).trans q_E_15_35
  have q_E_12_37 : q (.inl E_12_37) = q (.inl E_12_37) := rfl
  have q_E_38_88 : q (.inl E_38_88) = q (.inl E_12_37) := (hpair (12,37,38,88) (by decide) E_12_37 E_38_88 _ _ _ _ hE_12_37 hE_38_88 rfl rfl rfl rfl).symm.trans q_E_12_37
  have q_E_26_89 : q (.inl E_26_89) = q (.inl E_12_37) := (hpair (38,88,26,89) (by decide) E_38_88 E_26_89 _ _ _ _ hE_38_88 hE_26_89 rfl rfl rfl rfl).symm.trans q_E_38_88
  have q_E_25_97 : q (.inl E_25_97) = q (.inl E_12_37) := (hpair (25,97,26,89) (by decide) E_25_97 E_26_89 _ _ _ _ hE_25_97 hE_26_89 rfl rfl rfl rfl).trans q_E_26_89
  have q_E_50_98 : q (.inl E_50_98) = q (.inl E_12_37) := (hpair (25,97,50,98) (by decide) E_25_97 E_50_98 _ _ _ _ hE_25_97 hE_50_98 rfl rfl rfl rfl).symm.trans q_E_25_97
  have q_E_49_115 : q (.inl E_49_115) = q (.inl E_12_37) := (hpair (49,115,50,98) (by decide) E_49_115 E_50_98 _ _ _ _ hE_49_115 hE_50_98 rfl rfl rfl rfl).trans q_E_50_98
  have q_E_41_116 : q (.inl E_41_116) = q (.inl E_12_37) := (hpair (49,115,41,116) (by decide) E_49_115 E_41_116 _ _ _ _ hE_49_115 hE_41_116 rfl rfl rfl rfl).symm.trans q_E_49_115
  have q_E_40_71 : q (.inl E_40_71) = q (.inl E_12_37) := (hpair (40,71,41,116) (by decide) E_40_71 E_41_116 _ _ _ _ hE_40_71 hE_41_116 rfl rfl rfl rfl).trans q_E_41_116
  have q_E_70_122 : q (.inl E_70_122) = q (.inl E_12_37) := (hpair (70,122,40,71) (by decide) E_70_122 E_40_71 _ _ _ _ hE_70_122 hE_40_71 rfl rfl rfl rfl).trans q_E_40_71
  have q_E_106_121 : q (.inl E_106_121) = q (.inl E_12_37) := (hpair (106,121,70,122) (by decide) E_106_121 E_70_122 _ _ _ _ hE_106_121 hE_70_122 rfl rfl rfl rfl).trans q_E_70_122
  have q_E_107_112 : q (.inl E_107_112) = q (.inl E_12_37) := (hpair (106,121,107,112) (by decide) E_106_121 E_107_112 _ _ _ _ hE_106_121 hE_107_112 rfl rfl rfl rfl).symm.trans q_E_106_121
  have q_E_56_113 : q (.inl E_56_113) = q (.inl E_12_37) := (hpair (107,112,56,113) (by decide) E_107_112 E_56_113 _ _ _ _ hE_107_112 hE_56_113 rfl rfl rfl rfl).symm.trans q_E_107_112
  have q_E_55_103 : q (.inl E_55_103) = q (.inl E_12_37) := (hpair (55,103,56,113) (by decide) E_55_103 E_56_113 _ _ _ _ hE_55_103 hE_56_113 rfl rfl rfl rfl).trans q_E_56_113
  have q_E_53_104 : q (.inl E_53_104) = q (.inl E_12_37) := (hpair (55,103,53,104) (by decide) E_55_103 E_53_104 _ _ _ _ hE_55_103 hE_53_104 rfl rfl rfl rfl).symm.trans q_E_55_103
  have q_E_52_124 : q (.inl E_52_124) = q (.inl E_12_37) := (hpair (52,124,53,104) (by decide) E_52_124 E_53_104 _ _ _ _ hE_52_124 hE_53_104 rfl rfl rfl rfl).trans q_E_53_104
  have q_E_101_125 : q (.inl E_101_125) = q (.inl E_12_37) := (hpair (52,124,101,125) (by decide) E_52_124 E_101_125 _ _ _ _ hE_52_124 hE_101_125 rfl rfl rfl rfl).symm.trans q_E_52_124
  have q_E_64_100 : q (.inl E_64_100) = q (.inl E_12_37) := (hpair (64,100,101,125) (by decide) E_64_100 E_101_125 _ _ _ _ hE_64_100 hE_101_125 rfl rfl rfl rfl).trans q_E_101_125
  have q_E_65_85 : q (.inl E_65_85) = q (.inl E_12_37) := (hpair (64,100,65,85) (by decide) E_64_100 E_65_85 _ _ _ _ hE_64_100 hE_65_85 rfl rfl rfl rfl).symm.trans q_E_64_100
  have q_E_86_92 : q (.inl E_86_92) = q (.inl E_12_37) := (hpair (65,85,86,92) (by decide) E_65_85 E_86_92 _ _ _ _ hE_65_85 hE_86_92 rfl rfl rfl rfl).symm.trans q_E_65_85
  have q_E_83_91 : q (.inl E_83_91) = q (.inl E_12_37) := (hpair (83,91,86,92) (by decide) E_83_91 E_86_92 _ _ _ _ hE_83_91 hE_86_92 rfl rfl rfl rfl).trans q_E_86_92
  have q_E_82_110 : q (.inl E_82_110) = q (.inl E_12_37) := (hpair (82,110,83,91) (by decide) E_82_110 E_83_91 _ _ _ _ hE_82_110 hE_83_91 rfl rfl rfl rfl).trans q_E_83_91
  have q_E_95_109 : q (.inl E_95_109) = q (.inl E_12_37) := (hpair (95,109,82,110) (by decide) E_95_109 E_82_110 _ _ _ _ hE_95_109 hE_82_110 rfl rfl rfl rfl).trans q_E_82_110
  have q_E_76_94 : q (.inl E_76_94) = q (.inl E_12_37) := (hpair (76,94,95,109) (by decide) E_76_94 E_95_109 _ _ _ _ hE_76_94 hE_95_109 rfl rfl rfl rfl).trans q_E_95_109
  have q_E_77_79 : q (.inl E_77_79) = q (.inl E_12_37) := (hpair (76,94,77,79) (by decide) E_76_94 E_77_79 _ _ _ _ hE_76_94 hE_77_79 rfl rfl rfl rfl).symm.trans q_E_76_94
  have q_E_46_80 : q (.inl E_46_80) = q (.inl E_12_37) := (hpair (77,79,46,80) (by decide) E_77_79 E_46_80 _ _ _ _ hE_77_79 hE_46_80 rfl rfl rfl rfl).symm.trans q_E_77_79
  have q_E_47_118 : q (.inl E_47_118) = q (.inl E_12_37) := (hpair (46,80,47,118) (by decide) E_46_80 E_47_118 _ _ _ _ hE_46_80 hE_47_118 rfl rfl rfl rfl).symm.trans q_E_46_80
  have q_E_74_119 : q (.inl E_74_119) = q (.inl E_12_37) := (hpair (47,118,74,119) (by decide) E_47_118 E_74_119 _ _ _ _ hE_47_118 hE_74_119 rfl rfl rfl rfl).symm.trans q_E_47_118
  have q_E_44_73 : q (.inl E_44_73) = q (.inl E_12_37) := (hpair (44,73,74,119) (by decide) E_44_73 E_74_119 _ _ _ _ hE_44_73 hE_74_119 rfl rfl rfl rfl).trans q_E_74_119
  have q_E_43_62 : q (.inl E_43_62) = q (.inl E_12_37) := (hpair (43,62,44,73) (by decide) E_43_62 E_44_73 _ _ _ _ hE_43_62 hE_44_73 rfl rfl rfl rfl).trans q_E_44_73
  have q_E_61_128 : q (.inl E_61_128) = q (.inl E_12_37) := (hpair (61,128,43,62) (by decide) E_61_128 E_43_62 _ _ _ _ hE_61_128 hE_43_62 rfl rfl rfl rfl).trans q_E_43_62
  have q_E_58_127 : q (.inl E_58_127) = q (.inl E_12_37) := (hpair (58,127,61,128) (by decide) E_58_127 E_61_128 _ _ _ _ hE_58_127 hE_61_128 rfl rfl rfl rfl).trans q_E_61_128
  have q_E_59_67 : q (.inl E_59_67) = q (.inl E_12_37) := (hpair (58,127,59,67) (by decide) E_58_127 E_59_67 _ _ _ _ hE_58_127 hE_59_67 rfl rfl rfl rfl).symm.trans q_E_58_127
  have q_E_68_131 : q (.inl E_68_131) = q (.inl E_12_37) := (hpair (59,67,68,131) (by decide) E_59_67 E_68_131 _ _ _ _ hE_59_67 hE_68_131 rfl rfl rfl rfl).symm.trans q_E_59_67
  have q_E_33_130 : q (.inl E_33_130) = q (.inl E_12_37) := (hpair (33,130,68,131) (by decide) E_33_130 E_68_131 _ _ _ _ hE_33_130 hE_68_131 rfl rfl rfl rfl).trans q_E_68_131
  have q_E_9_31 : q (.inl E_9_31) = q (.inl E_9_31) := rfl
  have q_E_24_32 : q (.inl E_24_32) = q (.inl E_9_31) := (hpair (9,31,24,32) (by decide) E_9_31 E_24_32 _ _ _ _ hE_9_31 hE_24_32 rfl rfl rfl rfl).symm.trans q_E_9_31
  refine ⟨fun col => ?_⟩
  have tri0 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 1 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 0 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 2 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 1 ≠ 132 * j + 0; omega) (by show 132 * j + 1 ≠ 132 * j + 2; omega) (by show 132 * j + 0 ≠ 132 * j + 2; omega))
    (by show (132 * j + 0) % 3 = 0; omega) (by show (132 * j + 1) % 3 ≠ 0; omega) (by show (132 * j + 2) % 3 ≠ 0; omega)
    (by show (132 * j + 1) / 3 = (132 * j + 0) / 3; omega) (by show (132 * j + 2) / 3 = (132 * j + 0) / 3; omega)
    (by show 132 * j + 1 ≠ 132 * j + 0; omega) (by show 132 * j + 2 ≠ 132 * j + 0; omega)
    E_1_6 E_1_67 E_0_34 E_2_10 E_2_91
    ⟨in1267_notR hR hE_1_6 (by show (132 * j + 1) / 3 ≠ (132 * j + 6) / 3; omega), by rw [hE_1_6]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_1_67 (by show (132 * j + 1) / 3 ≠ (132 * j + 67) / 3; omega), by rw [hE_1_67]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_1_6 hE_1_67 (by show ¬ (132 * j + 1 = 132 * j + 1 ∧ 132 * j + 6 = 132 * j + 67); omega) (by show ¬ (132 * j + 1 = 132 * j + 67 ∧ 132 * j + 6 = 132 * j + 1); omega)) ⟨in1267_notR hR hE_0_34 (by show (132 * j + 0) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_0_34]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_2_10 (by show (132 * j + 2) / 3 ≠ (132 * j + 10) / 3; omega), by rw [hE_2_10]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_2_91 (by show (132 * j + 2) / 3 ≠ (132 * j + 91) / 3; omega), by rw [hE_2_91]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_2_10 hE_2_91 (by show ¬ (132 * j + 2 = 132 * j + 2 ∧ 132 * j + 10 = 132 * j + 91); omega) (by show ¬ (132 * j + 2 = 132 * j + 91 ∧ 132 * j + 10 = 132 * j + 2); omega))
  have ne_2_0 : col (q (.inl E_1_6)) ≠ col (q (.inl E_1_67)) := by
    have h := col.valid tri0.2.2
    rwa [q_E_1_6, q_E_1_67] at h
  have tri1 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 1 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 0 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 2 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 1 ≠ 132 * j + 0; omega) (by show 132 * j + 1 ≠ 132 * j + 2; omega) (by show 132 * j + 0 ≠ 132 * j + 2; omega))
    (by show (132 * j + 0) % 3 = 0; omega) (by show (132 * j + 1) % 3 ≠ 0; omega) (by show (132 * j + 2) % 3 ≠ 0; omega)
    (by show (132 * j + 1) / 3 = (132 * j + 0) / 3; omega) (by show (132 * j + 2) / 3 = (132 * j + 0) / 3; omega)
    (by show 132 * j + 1 ≠ 132 * j + 0; omega) (by show 132 * j + 2 ≠ 132 * j + 0; omega)
    E_1_6 E_1_67 E_0_34 E_2_10 E_2_91
    ⟨in1267_notR hR hE_1_6 (by show (132 * j + 1) / 3 ≠ (132 * j + 6) / 3; omega), by rw [hE_1_6]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_1_67 (by show (132 * j + 1) / 3 ≠ (132 * j + 67) / 3; omega), by rw [hE_1_67]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_1_6 hE_1_67 (by show ¬ (132 * j + 1 = 132 * j + 1 ∧ 132 * j + 6 = 132 * j + 67); omega) (by show ¬ (132 * j + 1 = 132 * j + 67 ∧ 132 * j + 6 = 132 * j + 1); omega)) ⟨in1267_notR hR hE_0_34 (by show (132 * j + 0) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_0_34]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_2_10 (by show (132 * j + 2) / 3 ≠ (132 * j + 10) / 3; omega), by rw [hE_2_10]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_2_91 (by show (132 * j + 2) / 3 ≠ (132 * j + 91) / 3; omega), by rw [hE_2_91]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_2_10 hE_2_91 (by show ¬ (132 * j + 2 = 132 * j + 2 ∧ 132 * j + 10 = 132 * j + 91); omega) (by show ¬ (132 * j + 2 = 132 * j + 91 ∧ 132 * j + 10 = 132 * j + 2); omega))
  have ne_2_1 : col (q (.inl E_1_6)) ≠ col (q (.inl E_0_34)) := by
    have h := col.valid tri1.1.symm
    rwa [q_E_1_6, q_E_0_34] at h
  have tri2 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 1 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 0 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 2 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 1 ≠ 132 * j + 0; omega) (by show 132 * j + 1 ≠ 132 * j + 2; omega) (by show 132 * j + 0 ≠ 132 * j + 2; omega))
    (by show (132 * j + 0) % 3 = 0; omega) (by show (132 * j + 1) % 3 ≠ 0; omega) (by show (132 * j + 2) % 3 ≠ 0; omega)
    (by show (132 * j + 1) / 3 = (132 * j + 0) / 3; omega) (by show (132 * j + 2) / 3 = (132 * j + 0) / 3; omega)
    (by show 132 * j + 1 ≠ 132 * j + 0; omega) (by show 132 * j + 2 ≠ 132 * j + 0; omega)
    E_1_6 E_1_67 E_0_34 E_2_10 E_2_91
    ⟨in1267_notR hR hE_1_6 (by show (132 * j + 1) / 3 ≠ (132 * j + 6) / 3; omega), by rw [hE_1_6]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_1_67 (by show (132 * j + 1) / 3 ≠ (132 * j + 67) / 3; omega), by rw [hE_1_67]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_1_6 hE_1_67 (by show ¬ (132 * j + 1 = 132 * j + 1 ∧ 132 * j + 6 = 132 * j + 67); omega) (by show ¬ (132 * j + 1 = 132 * j + 67 ∧ 132 * j + 6 = 132 * j + 1); omega)) ⟨in1267_notR hR hE_0_34 (by show (132 * j + 0) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_0_34]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_2_10 (by show (132 * j + 2) / 3 ≠ (132 * j + 10) / 3; omega), by rw [hE_2_10]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_2_91 (by show (132 * j + 2) / 3 ≠ (132 * j + 91) / 3; omega), by rw [hE_2_91]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_2_10 hE_2_91 (by show ¬ (132 * j + 2 = 132 * j + 2 ∧ 132 * j + 10 = 132 * j + 91); omega) (by show ¬ (132 * j + 2 = 132 * j + 91 ∧ 132 * j + 10 = 132 * j + 2); omega))
  have ne_0_1 : col (q (.inl E_1_67)) ≠ col (q (.inl E_0_34)) := by
    have h := col.valid tri2.2.1.symm
    rwa [q_E_1_67, q_E_0_34] at h
  have tri3 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 7 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 6 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 8 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 7 ≠ 132 * j + 6; omega) (by show 132 * j + 7 ≠ 132 * j + 8; omega) (by show 132 * j + 6 ≠ 132 * j + 8; omega))
    (by show (132 * j + 6) % 3 = 0; omega) (by show (132 * j + 7) % 3 ≠ 0; omega) (by show (132 * j + 8) % 3 ≠ 0; omega)
    (by show (132 * j + 7) / 3 = (132 * j + 6) / 3; omega) (by show (132 * j + 8) / 3 = (132 * j + 6) / 3; omega)
    (by show 132 * j + 7 ≠ 132 * j + 6; omega) (by show 132 * j + 8 ≠ 132 * j + 6; omega)
    E_7_21 E_7_65 E_1_6 E_8_30 E_8_125
    ⟨in1267_notR hR hE_7_21 (by show (132 * j + 7) / 3 ≠ (132 * j + 21) / 3; omega), by rw [hE_7_21]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_7_65 (by show (132 * j + 7) / 3 ≠ (132 * j + 65) / 3; omega), by rw [hE_7_65]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_7_21 hE_7_65 (by show ¬ (132 * j + 7 = 132 * j + 7 ∧ 132 * j + 21 = 132 * j + 65); omega) (by show ¬ (132 * j + 7 = 132 * j + 65 ∧ 132 * j + 21 = 132 * j + 7); omega)) ⟨in1267_notR hR hE_1_6 (by show (132 * j + 1) / 3 ≠ (132 * j + 6) / 3; omega), by rw [hE_1_6]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_8_30 (by show (132 * j + 8) / 3 ≠ (132 * j + 30) / 3; omega), by rw [hE_8_30]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_8_125 (by show (132 * j + 8) / 3 ≠ (132 * j + 125) / 3; omega), by rw [hE_8_125]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_8_30 hE_8_125 (by show ¬ (132 * j + 8 = 132 * j + 8 ∧ 132 * j + 30 = 132 * j + 125); omega) (by show ¬ (132 * j + 8 = 132 * j + 125 ∧ 132 * j + 30 = 132 * j + 8); omega))
  have ne_2_3 : col (q (.inl E_1_6)) ≠ col (q (.inl E_7_21)) := by
    have h := col.valid tri3.1
    rwa [q_E_1_6, q_E_7_21] at h
  have tri4 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 19 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 18 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 20 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 19 ≠ 132 * j + 18; omega) (by show 132 * j + 19 ≠ 132 * j + 20; omega) (by show 132 * j + 18 ≠ 132 * j + 20; omega))
    (by show (132 * j + 18) % 3 = 0; omega) (by show (132 * j + 19) % 3 ≠ 0; omega) (by show (132 * j + 20) % 3 ≠ 0; omega)
    (by show (132 * j + 19) / 3 = (132 * j + 18) / 3; omega) (by show (132 * j + 20) / 3 = (132 * j + 18) / 3; omega)
    (by show 132 * j + 19 ≠ 132 * j + 18; omega) (by show 132 * j + 20 ≠ 132 * j + 18; omega)
    E_19_28 E_19_124 E_17_18 E_20_22 E_20_38
    ⟨in1267_notR hR hE_19_28 (by show (132 * j + 19) / 3 ≠ (132 * j + 28) / 3; omega), by rw [hE_19_28]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_19_124 (by show (132 * j + 19) / 3 ≠ (132 * j + 124) / 3; omega), by rw [hE_19_124]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_19_28 hE_19_124 (by show ¬ (132 * j + 19 = 132 * j + 19 ∧ 132 * j + 28 = 132 * j + 124); omega) (by show ¬ (132 * j + 19 = 132 * j + 124 ∧ 132 * j + 28 = 132 * j + 19); omega)) ⟨in1267_notR hR hE_17_18 (by show (132 * j + 17) / 3 ≠ (132 * j + 18) / 3; omega), by rw [hE_17_18]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_20_22 (by show (132 * j + 20) / 3 ≠ (132 * j + 22) / 3; omega), by rw [hE_20_22]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_20_38 (by show (132 * j + 20) / 3 ≠ (132 * j + 38) / 3; omega), by rw [hE_20_38]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_20_22 hE_20_38 (by show ¬ (132 * j + 20 = 132 * j + 20 ∧ 132 * j + 22 = 132 * j + 38); omega) (by show ¬ (132 * j + 20 = 132 * j + 38 ∧ 132 * j + 22 = 132 * j + 20); omega))
  have ne_2_7 : col (q (.inl E_1_6)) ≠ col (q (.inl E_19_28)) := by
    have h := col.valid tri4.1
    rwa [q_E_17_18, q_E_19_28] at h
  have tri5 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 16 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 15 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 17 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 16 ≠ 132 * j + 15; omega) (by show 132 * j + 16 ≠ 132 * j + 17; omega) (by show 132 * j + 15 ≠ 132 * j + 17; omega))
    (by show (132 * j + 15) % 3 = 0; omega) (by show (132 * j + 16) % 3 ≠ 0; omega) (by show (132 * j + 17) % 3 ≠ 0; omega)
    (by show (132 * j + 16) / 3 = (132 * j + 15) / 3; omega) (by show (132 * j + 17) / 3 = (132 * j + 15) / 3; omega)
    (by show 132 * j + 16 ≠ 132 * j + 15; omega) (by show 132 * j + 17 ≠ 132 * j + 15; omega)
    E_14_16 E_16_106 E_15_35 E_17_18 E_17_115
    ⟨in1267_notR hR hE_14_16 (by show (132 * j + 14) / 3 ≠ (132 * j + 16) / 3; omega), by rw [hE_14_16]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_16_106 (by show (132 * j + 16) / 3 ≠ (132 * j + 106) / 3; omega), by rw [hE_16_106]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_14_16 hE_16_106 (by show ¬ (132 * j + 14 = 132 * j + 16 ∧ 132 * j + 16 = 132 * j + 106); omega) (by show ¬ (132 * j + 14 = 132 * j + 106 ∧ 132 * j + 16 = 132 * j + 16); omega)) ⟨in1267_notR hR hE_15_35 (by show (132 * j + 15) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_15_35]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_17_18 (by show (132 * j + 17) / 3 ≠ (132 * j + 18) / 3; omega), by rw [hE_17_18]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_17_115 (by show (132 * j + 17) / 3 ≠ (132 * j + 115) / 3; omega), by rw [hE_17_115]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_17_18 hE_17_115 (by show ¬ (132 * j + 17 = 132 * j + 17 ∧ 132 * j + 18 = 132 * j + 115); omega) (by show ¬ (132 * j + 17 = 132 * j + 115 ∧ 132 * j + 18 = 132 * j + 17); omega))
  have ne_2_6 : col (q (.inl E_1_6)) ≠ col (q (.inl E_15_35)) := by
    have h := col.valid tri5.1.symm
    rwa [q_E_14_16, q_E_15_35] at h
  have tri6 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 13 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 12 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 14 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 13 ≠ 132 * j + 12; omega) (by show 132 * j + 13 ≠ 132 * j + 14; omega) (by show 132 * j + 12 ≠ 132 * j + 14; omega))
    (by show (132 * j + 12) % 3 = 0; omega) (by show (132 * j + 13) % 3 ≠ 0; omega) (by show (132 * j + 14) % 3 ≠ 0; omega)
    (by show (132 * j + 13) / 3 = (132 * j + 12) / 3; omega) (by show (132 * j + 14) / 3 = (132 * j + 12) / 3; omega)
    (by show 132 * j + 13 ≠ 132 * j + 12; omega) (by show 132 * j + 14 ≠ 132 * j + 12; omega)
    E_11_13 E_13_79 E_12_37 E_14_16 E_14_85
    ⟨in1267_notR hR hE_11_13 (by show (132 * j + 11) / 3 ≠ (132 * j + 13) / 3; omega), by rw [hE_11_13]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_13_79 (by show (132 * j + 13) / 3 ≠ (132 * j + 79) / 3; omega), by rw [hE_13_79]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_11_13 hE_13_79 (by show ¬ (132 * j + 11 = 132 * j + 13 ∧ 132 * j + 13 = 132 * j + 79); omega) (by show ¬ (132 * j + 11 = 132 * j + 79 ∧ 132 * j + 13 = 132 * j + 13); omega)) ⟨in1267_notR hR hE_12_37 (by show (132 * j + 12) / 3 ≠ (132 * j + 37) / 3; omega), by rw [hE_12_37]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_14_16 (by show (132 * j + 14) / 3 ≠ (132 * j + 16) / 3; omega), by rw [hE_14_16]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_14_85 (by show (132 * j + 14) / 3 ≠ (132 * j + 85) / 3; omega), by rw [hE_14_85]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_14_16 hE_14_85 (by show ¬ (132 * j + 14 = 132 * j + 14 ∧ 132 * j + 16 = 132 * j + 85); omega) (by show ¬ (132 * j + 14 = 132 * j + 85 ∧ 132 * j + 16 = 132 * j + 14); omega))
  have ne_2_5 : col (q (.inl E_1_6)) ≠ col (q (.inl E_12_37)) := by
    have h := col.valid tri6.1.symm
    rwa [q_E_11_13, q_E_12_37] at h
  have tri7 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 10 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 9 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 11 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 10 ≠ 132 * j + 9; omega) (by show 132 * j + 10 ≠ 132 * j + 11; omega) (by show 132 * j + 9 ≠ 132 * j + 11; omega))
    (by show (132 * j + 9) % 3 = 0; omega) (by show (132 * j + 10) % 3 ≠ 0; omega) (by show (132 * j + 11) % 3 ≠ 0; omega)
    (by show (132 * j + 10) / 3 = (132 * j + 9) / 3; omega) (by show (132 * j + 11) / 3 = (132 * j + 9) / 3; omega)
    (by show 132 * j + 10 ≠ 132 * j + 9; omega) (by show 132 * j + 11 ≠ 132 * j + 9; omega)
    E_2_10 E_10_116 E_9_31 E_11_13 E_11_113
    ⟨in1267_notR hR hE_2_10 (by show (132 * j + 2) / 3 ≠ (132 * j + 10) / 3; omega), by rw [hE_2_10]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_10_116 (by show (132 * j + 10) / 3 ≠ (132 * j + 116) / 3; omega), by rw [hE_10_116]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_2_10 hE_10_116 (by show ¬ (132 * j + 2 = 132 * j + 10 ∧ 132 * j + 10 = 132 * j + 116); omega) (by show ¬ (132 * j + 2 = 132 * j + 116 ∧ 132 * j + 10 = 132 * j + 10); omega)) ⟨in1267_notR hR hE_9_31 (by show (132 * j + 9) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_9_31]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_11_13 (by show (132 * j + 11) / 3 ≠ (132 * j + 13) / 3; omega), by rw [hE_11_13]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_11_113 (by show (132 * j + 11) / 3 ≠ (132 * j + 113) / 3; omega), by rw [hE_11_113]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_11_13 hE_11_113 (by show ¬ (132 * j + 11 = 132 * j + 11 ∧ 132 * j + 13 = 132 * j + 113); omega) (by show ¬ (132 * j + 11 = 132 * j + 113 ∧ 132 * j + 13 = 132 * j + 11); omega))
  have ne_2_4 : col (q (.inl E_1_6)) ≠ col (q (.inl E_9_31)) := by
    have h := col.valid tri7.1.symm
    rwa [q_E_2_10, q_E_9_31] at h
  have tri8 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 7 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 6 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 8 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 7 ≠ 132 * j + 6; omega) (by show 132 * j + 7 ≠ 132 * j + 8; omega) (by show 132 * j + 6 ≠ 132 * j + 8; omega))
    (by show (132 * j + 6) % 3 = 0; omega) (by show (132 * j + 7) % 3 ≠ 0; omega) (by show (132 * j + 8) % 3 ≠ 0; omega)
    (by show (132 * j + 7) / 3 = (132 * j + 6) / 3; omega) (by show (132 * j + 8) / 3 = (132 * j + 6) / 3; omega)
    (by show 132 * j + 7 ≠ 132 * j + 6; omega) (by show 132 * j + 8 ≠ 132 * j + 6; omega)
    E_7_21 E_7_65 E_1_6 E_8_30 E_8_125
    ⟨in1267_notR hR hE_7_21 (by show (132 * j + 7) / 3 ≠ (132 * j + 21) / 3; omega), by rw [hE_7_21]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_7_65 (by show (132 * j + 7) / 3 ≠ (132 * j + 65) / 3; omega), by rw [hE_7_65]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_7_21 hE_7_65 (by show ¬ (132 * j + 7 = 132 * j + 7 ∧ 132 * j + 21 = 132 * j + 65); omega) (by show ¬ (132 * j + 7 = 132 * j + 65 ∧ 132 * j + 21 = 132 * j + 7); omega)) ⟨in1267_notR hR hE_1_6 (by show (132 * j + 1) / 3 ≠ (132 * j + 6) / 3; omega), by rw [hE_1_6]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_8_30 (by show (132 * j + 8) / 3 ≠ (132 * j + 30) / 3; omega), by rw [hE_8_30]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_8_125 (by show (132 * j + 8) / 3 ≠ (132 * j + 125) / 3; omega), by rw [hE_8_125]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_8_30 hE_8_125 (by show ¬ (132 * j + 8 = 132 * j + 8 ∧ 132 * j + 30 = 132 * j + 125); omega) (by show ¬ (132 * j + 8 = 132 * j + 125 ∧ 132 * j + 30 = 132 * j + 8); omega))
  have ne_0_3 : col (q (.inl E_1_67)) ≠ col (q (.inl E_7_21)) := by
    have h := col.valid tri8.2.2.symm
    rwa [q_E_7_65, q_E_7_21] at h
  have tri9 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 4 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 3 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 5 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 4 ≠ 132 * j + 3; omega) (by show 132 * j + 4 ≠ 132 * j + 5; omega) (by show 132 * j + 3 ≠ 132 * j + 5; omega))
    (by show (132 * j + 3) % 3 = 0; omega) (by show (132 * j + 4) % 3 ≠ 0; omega) (by show (132 * j + 5) % 3 ≠ 0; omega)
    (by show (132 * j + 4) / 3 = (132 * j + 3) / 3; omega) (by show (132 * j + 5) / 3 = (132 * j + 3) / 3; omega)
    (by show 132 * j + 4 ≠ 132 * j + 3; omega) (by show 132 * j + 5 ≠ 132 * j + 3; omega)
    E_4_29 E_4_88 E_3_31 E_5_23 E_5_71
    ⟨in1267_notR hR hE_4_29 (by show (132 * j + 4) / 3 ≠ (132 * j + 29) / 3; omega), by rw [hE_4_29]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_4_88 (by show (132 * j + 4) / 3 ≠ (132 * j + 88) / 3; omega), by rw [hE_4_88]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_4_29 hE_4_88 (by show ¬ (132 * j + 4 = 132 * j + 4 ∧ 132 * j + 29 = 132 * j + 88); omega) (by show ¬ (132 * j + 4 = 132 * j + 88 ∧ 132 * j + 29 = 132 * j + 4); omega)) ⟨in1267_notR hR hE_3_31 (by show (132 * j + 3) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_3_31]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_5_23 (by show (132 * j + 5) / 3 ≠ (132 * j + 23) / 3; omega), by rw [hE_5_23]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_5_71 (by show (132 * j + 5) / 3 ≠ (132 * j + 71) / 3; omega), by rw [hE_5_71]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_5_23 hE_5_71 (by show ¬ (132 * j + 5 = 132 * j + 5 ∧ 132 * j + 23 = 132 * j + 71); omega) (by show ¬ (132 * j + 5 = 132 * j + 71 ∧ 132 * j + 23 = 132 * j + 5); omega))
  have ne_0_7 : col (q (.inl E_1_67)) ≠ col (q (.inl E_19_28)) := by
    have h := col.valid tri9.2.2.symm
    rwa [q_E_4_88, q_E_4_29] at h
  have tri10 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 16 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 15 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 17 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 16 ≠ 132 * j + 15; omega) (by show 132 * j + 16 ≠ 132 * j + 17; omega) (by show 132 * j + 15 ≠ 132 * j + 17; omega))
    (by show (132 * j + 15) % 3 = 0; omega) (by show (132 * j + 16) % 3 ≠ 0; omega) (by show (132 * j + 17) % 3 ≠ 0; omega)
    (by show (132 * j + 16) / 3 = (132 * j + 15) / 3; omega) (by show (132 * j + 17) / 3 = (132 * j + 15) / 3; omega)
    (by show 132 * j + 16 ≠ 132 * j + 15; omega) (by show 132 * j + 17 ≠ 132 * j + 15; omega)
    E_14_16 E_16_106 E_15_35 E_17_18 E_17_115
    ⟨in1267_notR hR hE_14_16 (by show (132 * j + 14) / 3 ≠ (132 * j + 16) / 3; omega), by rw [hE_14_16]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_16_106 (by show (132 * j + 16) / 3 ≠ (132 * j + 106) / 3; omega), by rw [hE_16_106]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_14_16 hE_16_106 (by show ¬ (132 * j + 14 = 132 * j + 16 ∧ 132 * j + 16 = 132 * j + 106); omega) (by show ¬ (132 * j + 14 = 132 * j + 106 ∧ 132 * j + 16 = 132 * j + 16); omega)) ⟨in1267_notR hR hE_15_35 (by show (132 * j + 15) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_15_35]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_17_18 (by show (132 * j + 17) / 3 ≠ (132 * j + 18) / 3; omega), by rw [hE_17_18]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_17_115 (by show (132 * j + 17) / 3 ≠ (132 * j + 115) / 3; omega), by rw [hE_17_115]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_17_18 hE_17_115 (by show ¬ (132 * j + 17 = 132 * j + 17 ∧ 132 * j + 18 = 132 * j + 115); omega) (by show ¬ (132 * j + 17 = 132 * j + 115 ∧ 132 * j + 18 = 132 * j + 17); omega))
  have ne_0_6 : col (q (.inl E_1_67)) ≠ col (q (.inl E_15_35)) := by
    have h := col.valid tri10.2.1.symm
    rwa [q_E_16_106, q_E_15_35] at h
  have tri11 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 13 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 12 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 14 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 13 ≠ 132 * j + 12; omega) (by show 132 * j + 13 ≠ 132 * j + 14; omega) (by show 132 * j + 12 ≠ 132 * j + 14; omega))
    (by show (132 * j + 12) % 3 = 0; omega) (by show (132 * j + 13) % 3 ≠ 0; omega) (by show (132 * j + 14) % 3 ≠ 0; omega)
    (by show (132 * j + 13) / 3 = (132 * j + 12) / 3; omega) (by show (132 * j + 14) / 3 = (132 * j + 12) / 3; omega)
    (by show 132 * j + 13 ≠ 132 * j + 12; omega) (by show 132 * j + 14 ≠ 132 * j + 12; omega)
    E_11_13 E_13_79 E_12_37 E_14_16 E_14_85
    ⟨in1267_notR hR hE_11_13 (by show (132 * j + 11) / 3 ≠ (132 * j + 13) / 3; omega), by rw [hE_11_13]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_13_79 (by show (132 * j + 13) / 3 ≠ (132 * j + 79) / 3; omega), by rw [hE_13_79]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_11_13 hE_13_79 (by show ¬ (132 * j + 11 = 132 * j + 13 ∧ 132 * j + 13 = 132 * j + 79); omega) (by show ¬ (132 * j + 11 = 132 * j + 79 ∧ 132 * j + 13 = 132 * j + 13); omega)) ⟨in1267_notR hR hE_12_37 (by show (132 * j + 12) / 3 ≠ (132 * j + 37) / 3; omega), by rw [hE_12_37]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_14_16 (by show (132 * j + 14) / 3 ≠ (132 * j + 16) / 3; omega), by rw [hE_14_16]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_14_85 (by show (132 * j + 14) / 3 ≠ (132 * j + 85) / 3; omega), by rw [hE_14_85]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_14_16 hE_14_85 (by show ¬ (132 * j + 14 = 132 * j + 14 ∧ 132 * j + 16 = 132 * j + 85); omega) (by show ¬ (132 * j + 14 = 132 * j + 85 ∧ 132 * j + 16 = 132 * j + 14); omega))
  have ne_0_5 : col (q (.inl E_1_67)) ≠ col (q (.inl E_12_37)) := by
    have h := col.valid tri11.2.1.symm
    rwa [q_E_13_79, q_E_12_37] at h
  have tri12 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 10 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 9 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 11 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 10 ≠ 132 * j + 9; omega) (by show 132 * j + 10 ≠ 132 * j + 11; omega) (by show 132 * j + 9 ≠ 132 * j + 11; omega))
    (by show (132 * j + 9) % 3 = 0; omega) (by show (132 * j + 10) % 3 ≠ 0; omega) (by show (132 * j + 11) % 3 ≠ 0; omega)
    (by show (132 * j + 10) / 3 = (132 * j + 9) / 3; omega) (by show (132 * j + 11) / 3 = (132 * j + 9) / 3; omega)
    (by show 132 * j + 10 ≠ 132 * j + 9; omega) (by show 132 * j + 11 ≠ 132 * j + 9; omega)
    E_2_10 E_10_116 E_9_31 E_11_13 E_11_113
    ⟨in1267_notR hR hE_2_10 (by show (132 * j + 2) / 3 ≠ (132 * j + 10) / 3; omega), by rw [hE_2_10]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_10_116 (by show (132 * j + 10) / 3 ≠ (132 * j + 116) / 3; omega), by rw [hE_10_116]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_2_10 hE_10_116 (by show ¬ (132 * j + 2 = 132 * j + 10 ∧ 132 * j + 10 = 132 * j + 116); omega) (by show ¬ (132 * j + 2 = 132 * j + 116 ∧ 132 * j + 10 = 132 * j + 10); omega)) ⟨in1267_notR hR hE_9_31 (by show (132 * j + 9) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_9_31]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_11_13 (by show (132 * j + 11) / 3 ≠ (132 * j + 13) / 3; omega), by rw [hE_11_13]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_11_113 (by show (132 * j + 11) / 3 ≠ (132 * j + 113) / 3; omega), by rw [hE_11_113]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_11_13 hE_11_113 (by show ¬ (132 * j + 11 = 132 * j + 11 ∧ 132 * j + 13 = 132 * j + 113); omega) (by show ¬ (132 * j + 11 = 132 * j + 113 ∧ 132 * j + 13 = 132 * j + 11); omega))
  have ne_0_4 : col (q (.inl E_1_67)) ≠ col (q (.inl E_9_31)) := by
    have h := col.valid tri12.2.1.symm
    rwa [q_E_10_116, q_E_9_31] at h
  have tri13 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 31 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 30 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 32 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 31 ≠ 132 * j + 30; omega) (by show 132 * j + 31 ≠ 132 * j + 32; omega) (by show 132 * j + 30 ≠ 132 * j + 32; omega))
    (by show (132 * j + 30) % 3 = 0; omega) (by show (132 * j + 31) % 3 ≠ 0; omega) (by show (132 * j + 32) % 3 ≠ 0; omega)
    (by show (132 * j + 31) / 3 = (132 * j + 30) / 3; omega) (by show (132 * j + 32) / 3 = (132 * j + 30) / 3; omega)
    (by show 132 * j + 31 ≠ 132 * j + 30; omega) (by show 132 * j + 32 ≠ 132 * j + 30; omega)
    E_3_31 E_9_31 E_8_30 E_24_32 E_32_35
    ⟨in1267_notR hR hE_3_31 (by show (132 * j + 3) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_3_31]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_9_31 (by show (132 * j + 9) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_9_31]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_3_31 hE_9_31 (by show ¬ (132 * j + 3 = 132 * j + 9 ∧ 132 * j + 31 = 132 * j + 31); omega) (by show ¬ (132 * j + 3 = 132 * j + 31 ∧ 132 * j + 31 = 132 * j + 9); omega)) ⟨in1267_notR hR hE_8_30 (by show (132 * j + 8) / 3 ≠ (132 * j + 30) / 3; omega), by rw [hE_8_30]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_24_32 (by show (132 * j + 24) / 3 ≠ (132 * j + 32) / 3; omega), by rw [hE_24_32]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_32_35 (by show (132 * j + 32) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_32_35]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_24_32 hE_32_35 (by show ¬ (132 * j + 24 = 132 * j + 32 ∧ 132 * j + 32 = 132 * j + 35); omega) (by show ¬ (132 * j + 24 = 132 * j + 35 ∧ 132 * j + 32 = 132 * j + 32); omega))
  have ne_1_3 : col (q (.inl E_0_34)) ≠ col (q (.inl E_7_21)) := by
    have h := col.valid tri13.1.symm
    rwa [q_E_3_31, q_E_8_30] at h
  have tri14 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 4 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 3 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 5 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 4 ≠ 132 * j + 3; omega) (by show 132 * j + 4 ≠ 132 * j + 5; omega) (by show 132 * j + 3 ≠ 132 * j + 5; omega))
    (by show (132 * j + 3) % 3 = 0; omega) (by show (132 * j + 4) % 3 ≠ 0; omega) (by show (132 * j + 5) % 3 ≠ 0; omega)
    (by show (132 * j + 4) / 3 = (132 * j + 3) / 3; omega) (by show (132 * j + 5) / 3 = (132 * j + 3) / 3; omega)
    (by show 132 * j + 4 ≠ 132 * j + 3; omega) (by show 132 * j + 5 ≠ 132 * j + 3; omega)
    E_4_29 E_4_88 E_3_31 E_5_23 E_5_71
    ⟨in1267_notR hR hE_4_29 (by show (132 * j + 4) / 3 ≠ (132 * j + 29) / 3; omega), by rw [hE_4_29]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_4_88 (by show (132 * j + 4) / 3 ≠ (132 * j + 88) / 3; omega), by rw [hE_4_88]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_4_29 hE_4_88 (by show ¬ (132 * j + 4 = 132 * j + 4 ∧ 132 * j + 29 = 132 * j + 88); omega) (by show ¬ (132 * j + 4 = 132 * j + 88 ∧ 132 * j + 29 = 132 * j + 4); omega)) ⟨in1267_notR hR hE_3_31 (by show (132 * j + 3) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_3_31]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_5_23 (by show (132 * j + 5) / 3 ≠ (132 * j + 23) / 3; omega), by rw [hE_5_23]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_5_71 (by show (132 * j + 5) / 3 ≠ (132 * j + 71) / 3; omega), by rw [hE_5_71]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_5_23 hE_5_71 (by show ¬ (132 * j + 5 = 132 * j + 5 ∧ 132 * j + 23 = 132 * j + 71); omega) (by show ¬ (132 * j + 5 = 132 * j + 71 ∧ 132 * j + 23 = 132 * j + 5); omega))
  have ne_1_7 : col (q (.inl E_0_34)) ≠ col (q (.inl E_19_28)) := by
    have h := col.valid tri14.1
    rwa [q_E_3_31, q_E_4_29] at h
  have tri15 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 34 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 33 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 35 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 34 ≠ 132 * j + 33; omega) (by show 132 * j + 34 ≠ 132 * j + 35; omega) (by show 132 * j + 33 ≠ 132 * j + 35; omega))
    (by show (132 * j + 33) % 3 = 0; omega) (by show (132 * j + 34) % 3 ≠ 0; omega) (by show (132 * j + 35) % 3 ≠ 0; omega)
    (by show (132 * j + 34) / 3 = (132 * j + 33) / 3; omega) (by show (132 * j + 35) / 3 = (132 * j + 33) / 3; omega)
    (by show 132 * j + 34 ≠ 132 * j + 33; omega) (by show 132 * j + 35 ≠ 132 * j + 33; omega)
    E_0_34 E_27_34 E_33_130 E_15_35 E_32_35
    ⟨in1267_notR hR hE_0_34 (by show (132 * j + 0) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_0_34]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_27_34 (by show (132 * j + 27) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_27_34]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_0_34 hE_27_34 (by show ¬ (132 * j + 0 = 132 * j + 27 ∧ 132 * j + 34 = 132 * j + 34); omega) (by show ¬ (132 * j + 0 = 132 * j + 34 ∧ 132 * j + 34 = 132 * j + 27); omega)) ⟨in1267_notR hR hE_33_130 (by show (132 * j + 33) / 3 ≠ (132 * j + 130) / 3; omega), by rw [hE_33_130]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_15_35 (by show (132 * j + 15) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_15_35]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_32_35 (by show (132 * j + 32) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_32_35]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_15_35 hE_32_35 (by show ¬ (132 * j + 15 = 132 * j + 32 ∧ 132 * j + 35 = 132 * j + 35); omega) (by show ¬ (132 * j + 15 = 132 * j + 35 ∧ 132 * j + 35 = 132 * j + 32); omega))
  have ne_1_6 : col (q (.inl E_0_34)) ≠ col (q (.inl E_15_35)) := by
    have h := col.valid tri15.2.2
    rwa [q_E_0_34, q_E_27_34] at h
  have tri16 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 34 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 33 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 35 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 34 ≠ 132 * j + 33; omega) (by show 132 * j + 34 ≠ 132 * j + 35; omega) (by show 132 * j + 33 ≠ 132 * j + 35; omega))
    (by show (132 * j + 33) % 3 = 0; omega) (by show (132 * j + 34) % 3 ≠ 0; omega) (by show (132 * j + 35) % 3 ≠ 0; omega)
    (by show (132 * j + 34) / 3 = (132 * j + 33) / 3; omega) (by show (132 * j + 35) / 3 = (132 * j + 33) / 3; omega)
    (by show 132 * j + 34 ≠ 132 * j + 33; omega) (by show 132 * j + 35 ≠ 132 * j + 33; omega)
    E_0_34 E_27_34 E_33_130 E_15_35 E_32_35
    ⟨in1267_notR hR hE_0_34 (by show (132 * j + 0) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_0_34]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_27_34 (by show (132 * j + 27) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_27_34]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_0_34 hE_27_34 (by show ¬ (132 * j + 0 = 132 * j + 27 ∧ 132 * j + 34 = 132 * j + 34); omega) (by show ¬ (132 * j + 0 = 132 * j + 34 ∧ 132 * j + 34 = 132 * j + 27); omega)) ⟨in1267_notR hR hE_33_130 (by show (132 * j + 33) / 3 ≠ (132 * j + 130) / 3; omega), by rw [hE_33_130]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_15_35 (by show (132 * j + 15) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_15_35]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_32_35 (by show (132 * j + 32) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_32_35]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_15_35 hE_32_35 (by show ¬ (132 * j + 15 = 132 * j + 32 ∧ 132 * j + 35 = 132 * j + 35); omega) (by show ¬ (132 * j + 15 = 132 * j + 35 ∧ 132 * j + 35 = 132 * j + 32); omega))
  have ne_1_5 : col (q (.inl E_0_34)) ≠ col (q (.inl E_12_37)) := by
    have h := col.valid tri16.1.symm
    rwa [q_E_0_34, q_E_33_130] at h
  have tri17 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 31 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 30 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 32 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 31 ≠ 132 * j + 30; omega) (by show 132 * j + 31 ≠ 132 * j + 32; omega) (by show 132 * j + 30 ≠ 132 * j + 32; omega))
    (by show (132 * j + 30) % 3 = 0; omega) (by show (132 * j + 31) % 3 ≠ 0; omega) (by show (132 * j + 32) % 3 ≠ 0; omega)
    (by show (132 * j + 31) / 3 = (132 * j + 30) / 3; omega) (by show (132 * j + 32) / 3 = (132 * j + 30) / 3; omega)
    (by show 132 * j + 31 ≠ 132 * j + 30; omega) (by show 132 * j + 32 ≠ 132 * j + 30; omega)
    E_3_31 E_9_31 E_8_30 E_24_32 E_32_35
    ⟨in1267_notR hR hE_3_31 (by show (132 * j + 3) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_3_31]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_9_31 (by show (132 * j + 9) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_9_31]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_3_31 hE_9_31 (by show ¬ (132 * j + 3 = 132 * j + 9 ∧ 132 * j + 31 = 132 * j + 31); omega) (by show ¬ (132 * j + 3 = 132 * j + 31 ∧ 132 * j + 31 = 132 * j + 9); omega)) ⟨in1267_notR hR hE_8_30 (by show (132 * j + 8) / 3 ≠ (132 * j + 30) / 3; omega), by rw [hE_8_30]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_24_32 (by show (132 * j + 24) / 3 ≠ (132 * j + 32) / 3; omega), by rw [hE_24_32]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_32_35 (by show (132 * j + 32) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_32_35]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_24_32 hE_32_35 (by show ¬ (132 * j + 24 = 132 * j + 32 ∧ 132 * j + 32 = 132 * j + 35); omega) (by show ¬ (132 * j + 24 = 132 * j + 35 ∧ 132 * j + 32 = 132 * j + 32); omega))
  have ne_1_4 : col (q (.inl E_0_34)) ≠ col (q (.inl E_9_31)) := by
    have h := col.valid tri17.2.2
    rwa [q_E_3_31, q_E_9_31] at h
  have tri18 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 22 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 21 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 23 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 22 ≠ 132 * j + 21; omega) (by show 132 * j + 22 ≠ 132 * j + 23; omega) (by show 132 * j + 21 ≠ 132 * j + 23; omega))
    (by show (132 * j + 21) % 3 = 0; omega) (by show (132 * j + 22) % 3 ≠ 0; omega) (by show (132 * j + 23) % 3 ≠ 0; omega)
    (by show (132 * j + 22) / 3 = (132 * j + 21) / 3; omega) (by show (132 * j + 23) / 3 = (132 * j + 21) / 3; omega)
    (by show 132 * j + 22 ≠ 132 * j + 21; omega) (by show 132 * j + 23 ≠ 132 * j + 21; omega)
    E_20_22 E_22_46 E_7_21 E_5_23 E_23_110
    ⟨in1267_notR hR hE_20_22 (by show (132 * j + 20) / 3 ≠ (132 * j + 22) / 3; omega), by rw [hE_20_22]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_22_46 (by show (132 * j + 22) / 3 ≠ (132 * j + 46) / 3; omega), by rw [hE_22_46]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_20_22 hE_22_46 (by show ¬ (132 * j + 20 = 132 * j + 22 ∧ 132 * j + 22 = 132 * j + 46); omega) (by show ¬ (132 * j + 20 = 132 * j + 46 ∧ 132 * j + 22 = 132 * j + 22); omega)) ⟨in1267_notR hR hE_7_21 (by show (132 * j + 7) / 3 ≠ (132 * j + 21) / 3; omega), by rw [hE_7_21]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_5_23 (by show (132 * j + 5) / 3 ≠ (132 * j + 23) / 3; omega), by rw [hE_5_23]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_23_110 (by show (132 * j + 23) / 3 ≠ (132 * j + 110) / 3; omega), by rw [hE_23_110]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_5_23 hE_23_110 (by show ¬ (132 * j + 5 = 132 * j + 23 ∧ 132 * j + 23 = 132 * j + 110); omega) (by show ¬ (132 * j + 5 = 132 * j + 110 ∧ 132 * j + 23 = 132 * j + 23); omega))
  have ne_3_7 : col (q (.inl E_7_21)) ≠ col (q (.inl E_19_28)) := by
    have h := col.valid tri18.1
    rwa [q_E_7_21, q_E_20_22] at h
  have tri19 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 28 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 27 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 29 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 28 ≠ 132 * j + 27; omega) (by show 132 * j + 28 ≠ 132 * j + 29; omega) (by show 132 * j + 27 ≠ 132 * j + 29; omega))
    (by show (132 * j + 27) % 3 = 0; omega) (by show (132 * j + 28) % 3 ≠ 0; omega) (by show (132 * j + 29) % 3 ≠ 0; omega)
    (by show (132 * j + 28) / 3 = (132 * j + 27) / 3; omega) (by show (132 * j + 29) / 3 = (132 * j + 27) / 3; omega)
    (by show 132 * j + 28 ≠ 132 * j + 27; omega) (by show 132 * j + 29 ≠ 132 * j + 27; omega)
    E_19_28 E_28_112 E_27_34 E_4_29 E_29_62
    ⟨in1267_notR hR hE_19_28 (by show (132 * j + 19) / 3 ≠ (132 * j + 28) / 3; omega), by rw [hE_19_28]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_28_112 (by show (132 * j + 28) / 3 ≠ (132 * j + 112) / 3; omega), by rw [hE_28_112]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_19_28 hE_28_112 (by show ¬ (132 * j + 19 = 132 * j + 28 ∧ 132 * j + 28 = 132 * j + 112); omega) (by show ¬ (132 * j + 19 = 132 * j + 112 ∧ 132 * j + 28 = 132 * j + 28); omega)) ⟨in1267_notR hR hE_27_34 (by show (132 * j + 27) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_27_34]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_4_29 (by show (132 * j + 4) / 3 ≠ (132 * j + 29) / 3; omega), by rw [hE_4_29]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_29_62 (by show (132 * j + 29) / 3 ≠ (132 * j + 62) / 3; omega), by rw [hE_29_62]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_4_29 hE_29_62 (by show ¬ (132 * j + 4 = 132 * j + 29 ∧ 132 * j + 29 = 132 * j + 62); omega) (by show ¬ (132 * j + 4 = 132 * j + 62 ∧ 132 * j + 29 = 132 * j + 29); omega))
  have ne_7_6 : col (q (.inl E_19_28)) ≠ col (q (.inl E_15_35)) := by
    have h := col.valid tri19.1.symm
    rwa [q_E_19_28, q_E_27_34] at h
  have tri20 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 34 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 33 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 35 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 34 ≠ 132 * j + 33; omega) (by show 132 * j + 34 ≠ 132 * j + 35; omega) (by show 132 * j + 33 ≠ 132 * j + 35; omega))
    (by show (132 * j + 33) % 3 = 0; omega) (by show (132 * j + 34) % 3 ≠ 0; omega) (by show (132 * j + 35) % 3 ≠ 0; omega)
    (by show (132 * j + 34) / 3 = (132 * j + 33) / 3; omega) (by show (132 * j + 35) / 3 = (132 * j + 33) / 3; omega)
    (by show 132 * j + 34 ≠ 132 * j + 33; omega) (by show 132 * j + 35 ≠ 132 * j + 33; omega)
    E_0_34 E_27_34 E_33_130 E_15_35 E_32_35
    ⟨in1267_notR hR hE_0_34 (by show (132 * j + 0) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_0_34]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_27_34 (by show (132 * j + 27) / 3 ≠ (132 * j + 34) / 3; omega), by rw [hE_27_34]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_0_34 hE_27_34 (by show ¬ (132 * j + 0 = 132 * j + 27 ∧ 132 * j + 34 = 132 * j + 34); omega) (by show ¬ (132 * j + 0 = 132 * j + 34 ∧ 132 * j + 34 = 132 * j + 27); omega)) ⟨in1267_notR hR hE_33_130 (by show (132 * j + 33) / 3 ≠ (132 * j + 130) / 3; omega), by rw [hE_33_130]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_15_35 (by show (132 * j + 15) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_15_35]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_32_35 (by show (132 * j + 32) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_32_35]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_15_35 hE_32_35 (by show ¬ (132 * j + 15 = 132 * j + 32 ∧ 132 * j + 35 = 132 * j + 35); omega) (by show ¬ (132 * j + 15 = 132 * j + 35 ∧ 132 * j + 35 = 132 * j + 32); omega))
  have ne_6_5 : col (q (.inl E_15_35)) ≠ col (q (.inl E_12_37)) := by
    have h := col.valid tri20.2.1.symm
    rwa [q_E_27_34, q_E_33_130] at h
  have tri21 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 25 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 24 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 26 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 25 ≠ 132 * j + 24; omega) (by show 132 * j + 25 ≠ 132 * j + 26; omega) (by show 132 * j + 24 ≠ 132 * j + 26; omega))
    (by show (132 * j + 24) % 3 = 0; omega) (by show (132 * j + 25) % 3 ≠ 0; omega) (by show (132 * j + 26) % 3 ≠ 0; omega)
    (by show (132 * j + 25) / 3 = (132 * j + 24) / 3; omega) (by show (132 * j + 26) / 3 = (132 * j + 24) / 3; omega)
    (by show 132 * j + 25 ≠ 132 * j + 24; omega) (by show 132 * j + 26 ≠ 132 * j + 24; omega)
    E_25_94 E_25_97 E_24_32 E_26_89 E_26_104
    ⟨in1267_notR hR hE_25_94 (by show (132 * j + 25) / 3 ≠ (132 * j + 94) / 3; omega), by rw [hE_25_94]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_25_97 (by show (132 * j + 25) / 3 ≠ (132 * j + 97) / 3; omega), by rw [hE_25_97]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_25_94 hE_25_97 (by show ¬ (132 * j + 25 = 132 * j + 25 ∧ 132 * j + 94 = 132 * j + 97); omega) (by show ¬ (132 * j + 25 = 132 * j + 97 ∧ 132 * j + 94 = 132 * j + 25); omega)) ⟨in1267_notR hR hE_24_32 (by show (132 * j + 24) / 3 ≠ (132 * j + 32) / 3; omega), by rw [hE_24_32]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_26_89 (by show (132 * j + 26) / 3 ≠ (132 * j + 89) / 3; omega), by rw [hE_26_89]; exact Sym2.mem_mk_left _ _⟩ ⟨in1267_notR hR hE_26_104 (by show (132 * j + 26) / 3 ≠ (132 * j + 104) / 3; omega), by rw [hE_26_104]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_26_89 hE_26_104 (by show ¬ (132 * j + 26 = 132 * j + 26 ∧ 132 * j + 89 = 132 * j + 104); omega) (by show ¬ (132 * j + 26 = 132 * j + 104 ∧ 132 * j + 89 = 132 * j + 26); omega))
  have ne_5_4 : col (q (.inl E_12_37)) ≠ col (q (.inl E_9_31)) := by
    have h := col.valid tri21.2.1.symm
    rwa [q_E_25_97, q_E_24_32] at h
  have tri22 := in1267_tri hvalid hdeg hsel (a := (in1267_mk k j 31 (in1267_lt hj (by norm_num)))) (b := (in1267_mk k j 30 (in1267_lt hj (by norm_num)))) (c := (in1267_mk k j 32 (in1267_lt hj (by norm_num))))
    (in1267_nodup3 (by show 132 * j + 31 ≠ 132 * j + 30; omega) (by show 132 * j + 31 ≠ 132 * j + 32; omega) (by show 132 * j + 30 ≠ 132 * j + 32; omega))
    (by show (132 * j + 30) % 3 = 0; omega) (by show (132 * j + 31) % 3 ≠ 0; omega) (by show (132 * j + 32) % 3 ≠ 0; omega)
    (by show (132 * j + 31) / 3 = (132 * j + 30) / 3; omega) (by show (132 * j + 32) / 3 = (132 * j + 30) / 3; omega)
    (by show 132 * j + 31 ≠ 132 * j + 30; omega) (by show 132 * j + 32 ≠ 132 * j + 30; omega)
    E_3_31 E_9_31 E_8_30 E_24_32 E_32_35
    ⟨in1267_notR hR hE_3_31 (by show (132 * j + 3) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_3_31]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_9_31 (by show (132 * j + 9) / 3 ≠ (132 * j + 31) / 3; omega), by rw [hE_9_31]; exact Sym2.mem_mk_right _ _⟩ (in1267_edge_ne hE_3_31 hE_9_31 (by show ¬ (132 * j + 3 = 132 * j + 9 ∧ 132 * j + 31 = 132 * j + 31); omega) (by show ¬ (132 * j + 3 = 132 * j + 31 ∧ 132 * j + 31 = 132 * j + 9); omega)) ⟨in1267_notR hR hE_8_30 (by show (132 * j + 8) / 3 ≠ (132 * j + 30) / 3; omega), by rw [hE_8_30]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_24_32 (by show (132 * j + 24) / 3 ≠ (132 * j + 32) / 3; omega), by rw [hE_24_32]; exact Sym2.mem_mk_right _ _⟩ ⟨in1267_notR hR hE_32_35 (by show (132 * j + 32) / 3 ≠ (132 * j + 35) / 3; omega), by rw [hE_32_35]; exact Sym2.mem_mk_left _ _⟩ (in1267_edge_ne hE_24_32 hE_32_35 (by show ¬ (132 * j + 24 = 132 * j + 32 ∧ 132 * j + 32 = 132 * j + 35); omega) (by show ¬ (132 * j + 24 = 132 * j + 35 ∧ 132 * j + 32 = 132 * j + 32); omega))
  have ne_4_3 : col (q (.inl E_9_31)) ≠ col (q (.inl E_7_21)) := by
    have h := col.valid tri22.2.1.symm
    rwa [q_E_9_31, q_E_8_30] at h
  exact op309_source_forest_odd_cycle_kernel (col (q (.inl E_1_6))) (col (q (.inl E_1_67))) (col (q (.inl E_0_34))) (col (q (.inl E_7_21))) (col (q (.inl E_19_28))) (col (q (.inl E_15_35))) (col (q (.inl E_12_37))) (col (q (.inl E_9_31)))
    ne_2_0 ne_2_1 ne_0_1 ne_2_3 ne_2_7 ne_2_6 ne_2_5 ne_2_4 ne_0_3 ne_0_7 ne_0_6 ne_0_5 ne_0_4 ne_1_3 ne_1_7 ne_1_6 ne_1_5 ne_1_4 ne_3_7 ne_7_6 ne_6_5 ne_5_4 ne_4_3
