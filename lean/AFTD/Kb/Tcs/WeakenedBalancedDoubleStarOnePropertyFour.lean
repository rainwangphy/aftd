import AFTD.Prelude
import AFTD.Kb.Tcs.DoubleStarGraph
import AFTD.Kb.Tcs.ColorAvoidingSubgraph

/-!
# weakened_balanced_double_star_one_property_four

Topic: graphs   Node: 854da22d5e12

Provenance: formalization of a published result. Source: arXiv:2612.18292 Theorem 3.1

Every 3-edge-colouring of the complete graph K_4 contains an isomorphic copy of the balanced double star D(1,1) avoiding at least one colour.
-/

def weakened_balanced_double_star_one_property_four_v0 : Bool ⊕ Fin 1 ⊕ Fin 1 := Sum.inr (Sum.inl 0)
def weakened_balanced_double_star_one_property_four_v1 : Bool ⊕ Fin 1 ⊕ Fin 1 := Sum.inl false
def weakened_balanced_double_star_one_property_four_v2 : Bool ⊕ Fin 1 ⊕ Fin 1 := Sum.inl true
def weakened_balanced_double_star_one_property_four_v3 : Bool ⊕ Fin 1 ⊕ Fin 1 := Sum.inr (Sum.inr 0)

lemma weakened_balanced_double_star_one_property_four_double_star_adj_cases
    {x y : Bool ⊕ Fin 1 ⊕ Fin 1} (h : (double_star_graph 1 1).Adj x y) :
    let v0 := weakened_balanced_double_star_one_property_four_v0
    let v1 := weakened_balanced_double_star_one_property_four_v1
    let v2 := weakened_balanced_double_star_one_property_four_v2
    let v3 := weakened_balanced_double_star_one_property_four_v3
    (x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0) ∨
    (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1) ∨
    (x = v2 ∧ y = v3) ∨ (x = v3 ∧ y = v2) := by
  rw [double_star_graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with hrel | hrel
  · rcases hrel with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · fin_cases i; right; left; exact ⟨rfl, rfl⟩
    · fin_cases j; right; right; right; right; left; exact ⟨rfl, rfl⟩
  · rcases hrel with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl⟩
    · fin_cases i; left; exact ⟨rfl, rfl⟩
    · fin_cases j; right; right; right; right; right; exact ⟨rfl, rfl⟩

def weakened_balanced_double_star_one_property_four_pathMap (p0 p1 p2 p3 : Fin 4) : Bool ⊕ Fin 1 ⊕ Fin 1 → Fin 4
  | Sum.inr (Sum.inl 0) => p0
  | Sum.inl false => p1
  | Sum.inl true => p2
  | Sum.inr (Sum.inr 0) => p3

lemma weakened_balanced_double_star_one_property_four_pathMap_injective {p0 p1 p2 p3 : Fin 4}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    Function.Injective (weakened_balanced_double_star_one_property_four_pathMap p0 p1 p2 p3) := by
  intro x y h
  rcases x with b | ⟨i⟩ | ⟨j⟩ <;> rcases y with b' | ⟨i'⟩ | ⟨j'⟩
  · cases b <;> cases b'
    · rfl
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h12 h).elim
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h12 h.symm).elim
    · rfl
  · fin_cases i'
    cases b
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h01 h.symm).elim
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h02 h.symm).elim
  · fin_cases j'
    cases b
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h13 h).elim
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h23 h).elim
  · fin_cases i
    cases b'
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h01 h).elim
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h02 h).elim
  · fin_cases i; fin_cases i'; rfl
  · fin_cases i; fin_cases j'
    dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h03 h).elim
  · fin_cases j
    cases b'
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h13 h.symm).elim
    · dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h23 h.symm).elim
  · fin_cases j; fin_cases i'
    dsimp [weakened_balanced_double_star_one_property_four_pathMap] at h; exact (h03 h.symm).elim
  · fin_cases j; fin_cases j'; rfl

lemma weakened_balanced_double_star_one_property_four_pathMap_adj {H : SimpleGraph (Fin 4)} {p0 p1 p2 p3 : Fin 4}
    (h01 : H.Adj p0 p1) (h12 : H.Adj p1 p2) (h23 : H.Adj p2 p3)
    {x y : Bool ⊕ Fin 1 ⊕ Fin 1} (h : (double_star_graph 1 1).Adj x y) :
    H.Adj (weakened_balanced_double_star_one_property_four_pathMap p0 p1 p2 p3 x)
      (weakened_balanced_double_star_one_property_four_pathMap p0 p1 p2 p3 y) := by
  have := weakened_balanced_double_star_one_property_four_double_star_adj_cases h
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h01.symm
  · exact h12
  · exact h12.symm
  · exact h23
  · exact h23.symm

lemma weakened_balanced_double_star_one_property_four_isContained_of_path {H : SimpleGraph (Fin 4)} {p0 p1 p2 p3 : Fin 4}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (a01 : H.Adj p0 p1) (a12 : H.Adj p1 p2) (a23 : H.Adj p2 p3) :
    (double_star_graph 1 1).IsContained H :=
  ⟨⟨⟨weakened_balanced_double_star_one_property_four_pathMap p0 p1 p2 p3,
      fun h => weakened_balanced_double_star_one_property_four_pathMap_adj a01 a12 a23 h⟩,
    weakened_balanced_double_star_one_property_four_pathMap_injective h01 h02 h03 h12 h13 h23⟩⟩

lemma weakened_balanced_double_star_one_property_four_mem_edgeSet {V : Type*} {u v : V} :
    s(u, v) ∈ (SimpleGraph.completeGraph V).edgeSet ↔ u ≠ v := by
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]

def weakened_balanced_double_star_one_property_four_k4Edge (u v : Fin 4) (h : u ≠ v) :
    (SimpleGraph.completeGraph (Fin 4)).edgeSet :=
  ⟨s(u, v), weakened_balanced_double_star_one_property_four_mem_edgeSet.mpr h⟩

lemma weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne
    (c : (SimpleGraph.completeGraph (Fin 4)).edgeSet → Fin 3) (j : Fin 3)
    (u v : Fin 4) (huv : u ≠ v)
    (hc : c (weakened_balanced_double_star_one_property_four_k4Edge u v huv) ≠ j) :
    (color_avoiding_subgraph (SimpleGraph.completeGraph (Fin 4)) c j).Adj u v := by
  rw [color_avoiding_subgraph, SimpleGraph.fromEdgeSet_adj]
  have h_mem : s(u, v) ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet :=
    weakened_balanced_double_star_one_property_four_mem_edgeSet.mpr huv
  have h_eq : (⟨s(u, v), h_mem⟩ : (SimpleGraph.completeGraph (Fin 4)).edgeSet) =
    weakened_balanced_double_star_one_property_four_k4Edge u v huv := Subtype.ext rfl
  exact ⟨⟨h_mem, h_eq.symm ▸ hc⟩, huv⟩

lemma weakened_balanced_double_star_one_property_four_three_paths_choice
    (c01 c12 c23 c13 c02 : Fin 3) :
    ∃ j : Fin 3,
      (c01 ≠ j ∧ c12 ≠ j ∧ c23 ≠ j) ∨
      (c01 ≠ j ∧ c13 ≠ j ∧ c23 ≠ j) ∨
      (c02 ≠ j ∧ c12 ≠ j ∧ c13 ≠ j) := by
  revert c01 c12 c23 c13 c02
  decide

/-- Every 3-edge-colouring of K_4 contains a 2-coloured copy of D(1,1). -/
theorem weakened_balanced_double_star_one_property_four :
    ∀ c : (SimpleGraph.completeGraph (Fin 4)).edgeSet → Fin 3,
      ∃ j : Fin 3, (double_star_graph 1 1).IsContained (color_avoiding_subgraph (SimpleGraph.completeGraph (Fin 4)) c j) := by
  intro c
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  let e01 := weakened_balanced_double_star_one_property_four_k4Edge 0 1 h01
  let e12 := weakened_balanced_double_star_one_property_four_k4Edge 1 2 h12
  let e23 := weakened_balanced_double_star_one_property_four_k4Edge 2 3 h23
  let e13 := weakened_balanced_double_star_one_property_four_k4Edge 1 3 h13
  let e02 := weakened_balanced_double_star_one_property_four_k4Edge 0 2 h02
  rcases weakened_balanced_double_star_one_property_four_three_paths_choice
    (c e01) (c e12) (c e23) (c e13) (c e02) with ⟨j, hA | hB | hC⟩
  · use j
    apply weakened_balanced_double_star_one_property_four_isContained_of_path h01 h02 h03 h12 h13 h23
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 0 1 h01 hA.1
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 1 2 h12 hA.2.1
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 2 3 h23 hA.2.2
  · use j
    apply weakened_balanced_double_star_one_property_four_isContained_of_path h01 h03 h02 h13 h12 h32
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 0 1 h01 hB.1
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 1 3 h13 hB.2.1
    · have h_symm : (color_avoiding_subgraph (SimpleGraph.completeGraph (Fin 4)) c j).Adj 3 2 :=
        (weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 2 3 h23 hB.2.2).symm
      exact h_symm
  · use j
    apply weakened_balanced_double_star_one_property_four_isContained_of_path h02 h01 h03 h21 (by decide) h13
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 0 2 h02 hC.1
    · have h_symm : (color_avoiding_subgraph (SimpleGraph.completeGraph (Fin 4)) c j).Adj 2 1 :=
        (weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 1 2 h12 hC.2.1).symm
      exact h_symm
    · exact weakened_balanced_double_star_one_property_four_k4_adj_of_edge_ne c j 1 3 h13 hC.2.2
