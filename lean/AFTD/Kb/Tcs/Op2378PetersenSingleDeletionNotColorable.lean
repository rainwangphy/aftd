import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# op_2378_petersen_single_deletion_not_colorable

Topic: graphs   Node: 506735ef2949

Provenance: helper lemma. step towards op_2378_partial_r_two

For every edge e of the witness graph, deleting e still leaves a graph whose line graph is not 3-colourable.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 100000000
set_option synthInstance.maxHeartbeats 0

def in1203_E : Fin 15 → Sym2 (Fin 10) := ![s(0,1), s(0,4), s(0,5), s(1,2), s(1,6), s(2,3), s(2,7), s(3,4), s(3,8), s(4,9), s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)]

theorem in1203_E_inj : Function.Injective in1203_E := by decide

def in1203_tail (e0 : ℕ) (c0 : Fin 3) (c1 : Fin 3) (c2 : Fin 3) (c3 : Fin 3) (c4 : Fin 3) (c5 : Fin 3) (c6 : Fin 3) (c7 : Fin 3) : Prop :=
    ∀ c8 : Fin 3, (e0 = 5 ∨ e0 = 8 ∨ c5 ≠ c8) → (e0 = 7 ∨ e0 = 8 ∨ c7 ≠ c8) →
    ∀ c9 : Fin 3, (e0 = 1 ∨ e0 = 9 ∨ c1 ≠ c9) → (e0 = 7 ∨ e0 = 9 ∨ c7 ≠ c9) →
    ∀ c10 : Fin 3, (e0 = 2 ∨ e0 = 10 ∨ c2 ≠ c10) → (e0 = 6 ∨ e0 = 10 ∨ c6 ≠ c10) →
    ∀ c11 : Fin 3, (e0 = 2 ∨ e0 = 11 ∨ c2 ≠ c11) → (e0 = 8 ∨ e0 = 11 ∨ c8 ≠ c11) → (e0 = 10 ∨ e0 = 11 ∨ c10 ≠ c11) →
    ∀ c12 : Fin 3, (e0 = 4 ∨ e0 = 12 ∨ c4 ≠ c12) → (e0 = 8 ∨ e0 = 12 ∨ c8 ≠ c12) → (e0 = 11 ∨ e0 = 12 ∨ c11 ≠ c12) →
    ∀ c13 : Fin 3, (e0 = 4 ∨ e0 = 13 ∨ c4 ≠ c13) → (e0 = 9 ∨ e0 = 13 ∨ c9 ≠ c13) → (e0 = 12 ∨ e0 = 13 ∨ c12 ≠ c13) →
    ∀ c14 : Fin 3, (e0 = 6 ∨ e0 = 14 ∨ c6 ≠ c14) → (e0 = 9 ∨ e0 = 14 ∨ c9 ≠ c14) → (e0 = 10 ∨ e0 = 14 ∨ c10 ≠ c14) → (e0 = 13 ∨ e0 = 14 ∨ c13 ≠ c14) →
    False

instance in1203_tail_dec (e0 : ℕ) (c0 : Fin 3) (c1 : Fin 3) (c2 : Fin 3) (c3 : Fin 3) (c4 : Fin 3) (c5 : Fin 3) (c6 : Fin 3) (c7 : Fin 3) : Decidable (in1203_tail e0 c0 c1 c2 c3 c4 c5 c6 c7) :=
  inferInstanceAs (Decidable (
    ∀ c8 : Fin 3, (e0 = 5 ∨ e0 = 8 ∨ c5 ≠ c8) → (e0 = 7 ∨ e0 = 8 ∨ c7 ≠ c8) →
    ∀ c9 : Fin 3, (e0 = 1 ∨ e0 = 9 ∨ c1 ≠ c9) → (e0 = 7 ∨ e0 = 9 ∨ c7 ≠ c9) →
    ∀ c10 : Fin 3, (e0 = 2 ∨ e0 = 10 ∨ c2 ≠ c10) → (e0 = 6 ∨ e0 = 10 ∨ c6 ≠ c10) →
    ∀ c11 : Fin 3, (e0 = 2 ∨ e0 = 11 ∨ c2 ≠ c11) → (e0 = 8 ∨ e0 = 11 ∨ c8 ≠ c11) → (e0 = 10 ∨ e0 = 11 ∨ c10 ≠ c11) →
    ∀ c12 : Fin 3, (e0 = 4 ∨ e0 = 12 ∨ c4 ≠ c12) → (e0 = 8 ∨ e0 = 12 ∨ c8 ≠ c12) → (e0 = 11 ∨ e0 = 12 ∨ c11 ≠ c12) →
    ∀ c13 : Fin 3, (e0 = 4 ∨ e0 = 13 ∨ c4 ≠ c13) → (e0 = 9 ∨ e0 = 13 ∨ c9 ≠ c13) → (e0 = 12 ∨ e0 = 13 ∨ c12 ≠ c13) →
    ∀ c14 : Fin 3, (e0 = 6 ∨ e0 = 14 ∨ c6 ≠ c14) → (e0 = 9 ∨ e0 = 14 ∨ c9 ≠ c14) → (e0 = 10 ∨ e0 = 14 ∨ c10 ≠ c14) → (e0 = 13 ∨ e0 = 14 ∨ c13 ≠ c14) →
    False))

theorem in1203_search : ∀ e0 : ℕ, e0 ≤ 15 →
    ∀ c0 : Fin 3,
    ∀ c1 : Fin 3, (e0 = 0 ∨ e0 = 1 ∨ c0 ≠ c1) →
    ∀ c2 : Fin 3, (e0 = 0 ∨ e0 = 2 ∨ c0 ≠ c2) → (e0 = 1 ∨ e0 = 2 ∨ c1 ≠ c2) →
    ∀ c3 : Fin 3, (e0 = 0 ∨ e0 = 3 ∨ c0 ≠ c3) →
    ∀ c4 : Fin 3, (e0 = 0 ∨ e0 = 4 ∨ c0 ≠ c4) → (e0 = 3 ∨ e0 = 4 ∨ c3 ≠ c4) →
    ∀ c5 : Fin 3, (e0 = 3 ∨ e0 = 5 ∨ c3 ≠ c5) →
    ∀ c6 : Fin 3, (e0 = 3 ∨ e0 = 6 ∨ c3 ≠ c6) → (e0 = 5 ∨ e0 = 6 ∨ c5 ≠ c6) →
    ∀ c7 : Fin 3, (e0 = 1 ∨ e0 = 7 ∨ c1 ≠ c7) → (e0 = 5 ∨ e0 = 7 ∨ c5 ≠ c7) →
    in1203_tail e0 c0 c1 c2 c3 c4 c5 c6 c7 := by
  decide +kernel

theorem in1203_core (e0 : ℕ) (he0 : e0 ≤ 15) (H : SimpleGraph (Fin 10))
    (hH : ∀ i : Fin 15, i.val ≠ e0 → in1203_E i ∈ H.edgeSet) : ¬ H.lineGraph.Colorable 3 := by
  classical
  rintro ⟨c⟩
  let f : Fin 15 → Fin 3 := fun i => if h : in1203_E i ∈ H.edgeSet then c ⟨in1203_E i, h⟩ else 0
  have hf : ∀ i j : Fin 15, i.val ≠ e0 → j.val ≠ e0 → i ≠ j →
      (∃ v, v ∈ in1203_E i ∧ v ∈ in1203_E j) → f i ≠ f j := by
    intro i j hi hj hij hv
    have hiH := hH i hi
    have hjH := hH j hj
    simp only [f, dif_pos hiH, dif_pos hjH]
    apply c.valid
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => hij (in1203_E_inj (congrArg Subtype.val h)), hv⟩
  have g : ∀ i j : Fin 15, (∃ v, v ∈ in1203_E i ∧ v ∈ in1203_E j) → i ≠ j →
      (e0 = i.val ∨ e0 = j.val ∨ f i ≠ f j) := by
    intro i j hv hij
    by_cases h1 : e0 = i.val
    · exact Or.inl h1
    by_cases h2 : e0 = j.val
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hf i j (Ne.symm h1) (Ne.symm h2) hij hv))
  exact in1203_search e0 he0 (f 0) (f 1) (g 0 1 ⟨0, by decide, by decide⟩ (by decide))
    (f 2) (g 0 2 ⟨0, by decide, by decide⟩ (by decide)) (g 1 2 ⟨0, by decide, by decide⟩ (by decide))
    (f 3) (g 0 3 ⟨1, by decide, by decide⟩ (by decide)) (f 4)
    (g 0 4 ⟨1, by decide, by decide⟩ (by decide)) (g 3 4 ⟨1, by decide, by decide⟩ (by decide)) (f 5)
    (g 3 5 ⟨2, by decide, by decide⟩ (by decide)) (f 6) (g 3 6 ⟨2, by decide, by decide⟩ (by decide))
    (g 5 6 ⟨2, by decide, by decide⟩ (by decide)) (f 7) (g 1 7 ⟨4, by decide, by decide⟩ (by decide))
    (g 5 7 ⟨3, by decide, by decide⟩ (by decide)) (f 8) (g 5 8 ⟨3, by decide, by decide⟩ (by decide))
    (g 7 8 ⟨3, by decide, by decide⟩ (by decide)) (f 9) (g 1 9 ⟨4, by decide, by decide⟩ (by decide))
    (g 7 9 ⟨4, by decide, by decide⟩ (by decide)) (f 10) (g 2 10 ⟨5, by decide, by decide⟩ (by decide))
    (g 6 10 ⟨7, by decide, by decide⟩ (by decide)) (f 11) (g 2 11 ⟨5, by decide, by decide⟩ (by decide))
    (g 8 11 ⟨8, by decide, by decide⟩ (by decide)) (g 10 11 ⟨5, by decide, by decide⟩ (by decide)) (f 12)
    (g 4 12 ⟨6, by decide, by decide⟩ (by decide)) (g 8 12 ⟨8, by decide, by decide⟩ (by decide)) (g 11 12 ⟨8, by decide, by decide⟩ (by decide))
    (f 13) (g 4 13 ⟨6, by decide, by decide⟩ (by decide)) (g 9 13 ⟨9, by decide, by decide⟩ (by decide))
    (g 12 13 ⟨6, by decide, by decide⟩ (by decide)) (f 14) (g 6 14 ⟨7, by decide, by decide⟩ (by decide))
    (g 9 14 ⟨9, by decide, by decide⟩ (by decide)) (g 10 14 ⟨7, by decide, by decide⟩ (by decide)) (g 13 14 ⟨9, by decide, by decide⟩ (by decide))

/-- Deleting any single edge of the Petersen witness graph still leaves a non-3-edge-colourable graph (the Petersen graph has no 1-edge deletion making it 3-edge-colourable). -/
theorem op_2378_petersen_single_deletion_not_colorable :
    ∀ e ∈ op_2378_petersen_edges,
      ¬ (op_2378_petersen_graph.deleteEdges (↑({e} : Finset (Sym2 (Fin 10))) : Set (Sym2 (Fin 10)))).lineGraph.Colorable 3 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k : Fin 15, in1203_E k = e := by
    revert e
    decide
  subst hk
  apply in1203_core k.val (by omega)
  intro i hi
  rw [SimpleGraph.edgeSet_deleteEdges, op_2378_petersen_graph, SimpleGraph.edgeSet_fromEdgeSet]
  have hik : i ≠ k := fun h => hi (by rw [h])
  revert hik
  revert i k
  decide
