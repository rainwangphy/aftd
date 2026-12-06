import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# cut_vertex_minimum_target_obstruction_branch_counts

Topic: graphs   Node: 16a0ddd3b8be

Provenance: helper lemma. A test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1.

The rooted set counts in the three pendant-edge bundles of the explicit graph are respectively 16, 32, and 64.
-/

private lemma induced_connected_of_universal_p22
    {V : Type*} (G : SimpleGraph V) (v : V)
    (h : ∀ w, w ≠ v → G.Adj v w) (S : Set V) (hv : v ∈ S) :
    (G.induce S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hv⟩, ?_⟩
  intro w
  by_cases hw : (w : V) = v
  · have hw' : w = ⟨v, hv⟩ := Subtype.ext hw
    rw [hw']
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    exact h (w : V) hw

private lemma card_finset_containing_p22 {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {S : Finset V // v ∈ S} = 2 ^ (Fintype.card V - 1) := by
  classical
  have e : {S : Finset V // v ∈ S} ≃ Finset {w : V // w ≠ v} :=
  { toFun := fun S => S.1.subtype (fun w => w ≠ v)
    invFun := fun T => ⟨insert v (T.image Subtype.val), Finset.mem_insert_self v _⟩
    left_inv := by
      intro S
      apply Subtype.ext
      dsimp only
      have himg : (S.1.subtype (fun w => w ≠ v)).image Subtype.val = S.1.erase v := by
        ext x
        rw [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [Finset.mem_subtype] at ha
          exact ⟨a.2, ha⟩
        · rintro ⟨hxv, hxS⟩
          exact ⟨⟨x, hxv⟩, by rw [Finset.mem_subtype]; exact hxS, rfl⟩
      rw [himg, Finset.insert_erase S.2]
    right_inv := by
      intro T
      apply Finset.ext
      intro w
      rw [Finset.mem_subtype, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (h | ⟨a, ha, hav⟩)
        · exact absurd h w.2
        · have haw : a = w := Subtype.ext hav
          rwa [haw] at ha
      · intro hw
        exact Or.inr ⟨w, hw, rfl⟩ }
  rw [Fintype.card_congr e, Fintype.card_finset]
  congr 1
  rw [Fintype.card_subtype_compl (fun w : V => w = v), Fintype.card_subtype_eq v]

private lemma count_through_universal_p22
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (h : ∀ w, w ≠ v → G.Adj v w) :
    connected_vertex_subset_count_through G v = 2 ^ (Fintype.card V - 1) := by
  classical
  unfold connected_vertex_subset_count_through
  rw [← Fintype.card_subtype]
  have hcongr : Fintype.card {S : Finset V // v ∈ S ∧ (G.induce (↑S)).Connected}
      = Fintype.card {S : Finset V // v ∈ S} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl _)
      (fun S => ⟨fun hh => hh.1,
        fun hh => ⟨hh, induced_connected_of_universal_p22 G v h (↑S) hh⟩⟩)
  rw [hcongr]
  exact card_finset_containing_p22 v

private lemma adj_zero_of_p22 (x : Fin 22) (h7 : 7 ≤ x.val) (h11 : x.val < 11) :
    cut_vertex_minimum_target_obstruction_graph.Adj (0 : Fin 22) x := by
  have hne : x ≠ 0 := by
    intro h
    rw [h] at h7
    exact absurd h7 (by decide)
  simp only [cut_vertex_minimum_target_obstruction_graph, SimpleGraph.fromRel_adj]
  refine ⟨hne.symm, Or.inl ?_⟩
  simp only [Fin.val_zero, true_and]
  omega

private lemma adj_two_of_p22 (x : Fin 22) (h11 : 11 ≤ x.val) (h16 : x.val < 16) :
    cut_vertex_minimum_target_obstruction_graph.Adj (2 : Fin 22) x := by
  have hne : x ≠ 2 := by
    intro h
    rw [h] at h11
    exact absurd h11 (by decide)
  simp only [cut_vertex_minimum_target_obstruction_graph, SimpleGraph.fromRel_adj]
  refine ⟨hne.symm, Or.inl ?_⟩
  simp
  exact Or.inr ⟨h11, h16⟩

private lemma adj_four_of_p22 (x : Fin 22) (h16 : 16 ≤ x.val) :
    cut_vertex_minimum_target_obstruction_graph.Adj (4 : Fin 22) x := by
  have hne : x ≠ 4 := by
    intro h
    rw [h] at h16
    exact absurd h16 (by decide)
  have hlt := x.isLt
  simp only [cut_vertex_minimum_target_obstruction_graph, SimpleGraph.fromRel_adj]
  refine ⟨hne.symm, Or.inl ?_⟩
  simp
  exact Or.inr h16

theorem cut_vertex_minimum_target_obstruction_branch_counts :
  connected_vertex_subset_count_through
    (cut_vertex_minimum_target_obstruction_graph.induce
      {v | v.val = 0 ∨ (7 ≤ v.val ∧ v.val < 11)}) ⟨(0 : Fin 22), by decide⟩ = 16 ∧
  connected_vertex_subset_count_through
    (cut_vertex_minimum_target_obstruction_graph.induce
      {v | v.val = 2 ∨ (11 ≤ v.val ∧ v.val < 16)}) ⟨(2 : Fin 22), by decide⟩ = 32 ∧
  connected_vertex_subset_count_through
    (cut_vertex_minimum_target_obstruction_graph.induce
      {v | v.val = 4 ∨ (16 ≤ v.val ∧ v.val < 22)}) ⟨(4 : Fin 22), by decide⟩ = 64 := by
  have c0 : Fintype.card ↥{v : Fin 22 | v.val = 0 ∨ (7 ≤ v.val ∧ v.val < 11)} = 5 := by
    decide
  have c2 : Fintype.card ↥{v : Fin 22 | v.val = 2 ∨ (11 ≤ v.val ∧ v.val < 16)} = 6 := by
    decide
  have c4 : Fintype.card ↥{v : Fin 22 | v.val = 4 ∨ (16 ≤ v.val ∧ v.val < 22)} = 7 := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [count_through_universal_p22 _ _ (fun w hw => ?_), c0]
    · norm_num
    · have hval : (↑w : Fin 22).val ≠ 0 := by
        intro hh
        exact hw (Subtype.ext (Fin.ext hh))
      have h7 : 7 ≤ (↑w : Fin 22).val := by
        rcases w.2 with hh | ⟨h7, _⟩
        · exact absurd hh hval
        · exact h7
      have h11 : (↑w : Fin 22).val < 11 := by
        rcases w.2 with hh | ⟨_, h11⟩
        · exact absurd hh hval
        · exact h11
      exact adj_zero_of_p22 (↑w) h7 h11
  · rw [count_through_universal_p22 _ _ (fun w hw => ?_), c2]
    · norm_num
    · have hval : (↑w : Fin 22).val ≠ 2 := by
        intro hh
        exact hw (Subtype.ext (Fin.ext hh))
      have hge : 11 ≤ (↑w : Fin 22).val := by
        rcases w.2 with hh | ⟨h7, _⟩
        · exact absurd hh hval
        · exact h7
      have hlt : (↑w : Fin 22).val < 16 := by
        rcases w.2 with hh | ⟨_, h11⟩
        · exact absurd hh hval
        · exact h11
      exact adj_two_of_p22 (↑w) hge hlt
  · rw [count_through_universal_p22 _ _ (fun w hw => ?_), c4]
    · norm_num
    · have hval : (↑w : Fin 22).val ≠ 4 := by
        intro hh
        exact hw (Subtype.ext (Fin.ext hh))
      have hge : 16 ≤ (↑w : Fin 22).val := by
        rcases w.2 with hh | ⟨h7, _⟩
        · exact absurd hh hval
        · exact h7
      exact adj_four_of_p22 (↑w) hge
