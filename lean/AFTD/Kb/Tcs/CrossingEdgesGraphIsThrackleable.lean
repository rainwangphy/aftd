import AFTD.Prelude
import AFTD.Kb.Tcs.IsThrackleable
import AFTD.Kb.Tcs.CrossingEdgesGraph
import AFTD.Kb.Tcs.IsProperCrossingAtAxes
import AFTD.Kb.Tcs.IsProperCrossingAtSymm
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# crossing_edges_graph_is_thrackleable

Topic: graphs   Node: b240dcfd002a

Provenance: helper lemma. sanity lemma for the thrackle definitions used to state OP-3126 (arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs))

The graph on Fin 4 with the two disjoint edges {0,1} and {2,3} is thrackleable: draw them as the two unit segments of the coordinate axes, crossing properly at the origin.
-/

theorem crossing_edges_graph_is_thrackleable : IsThrackleable crossingEdgesGraph := by
  have hne : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
  have hmem : ∀ e : Sym2 (Fin 4), e ∈ crossingEdgesGraph.edgeSet → e = s(0, 1) ∨ e = s(2, 3) := by
    intro e he
    simp only [crossingEdgesGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    exact he.1
  let pos : Fin 4 → ℝ × ℝ := ![(-1, 0), (1, 0), (0, -1), (0, 1)]
  let arc : Sym2 (Fin 4) → ℝ → ℝ × ℝ := fun e t =>
    if e = s(0, 1) then (2 * t - 1, 0) else (0, 2 * t - 1)
  have ha1 : arc s(0, 1) = fun t => (2 * t - 1, 0) := by funext t; simp [arc]
  have ha2 : arc s(2, 3) = fun t => (0, 2 * t - 1) := by funext t; simp [arc, hne]
  have hA : arc s(0, 1) '' Set.Icc 0 1 = {q : ℝ × ℝ | q.2 = 0 ∧ |q.1| ≤ 1} := by
    rw [ha1]; ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_Icc, Prod.mk.injEq, Set.mem_setOf_eq, abs_le]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl, rfl⟩; exact ⟨rfl, by linarith, by linarith⟩
    · rintro ⟨rfl, h0, h1⟩; exact ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, by ring, rfl⟩
  have hB : arc s(2, 3) '' Set.Icc 0 1 = {q : ℝ × ℝ | q.1 = 0 ∧ |q.2| ≤ 1} := by
    rw [ha2]; ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_Icc, Prod.mk.injEq, Set.mem_setOf_eq, abs_le]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl, rfl⟩; exact ⟨rfl, by linarith, by linarith⟩
    · rintro ⟨rfl, h0, h1⟩; exact ⟨(y + 1) / 2, ⟨by linarith, by linarith⟩, rfl, by ring⟩
  have hAB : {q : ℝ × ℝ | q.2 = 0 ∧ |q.1| ≤ 1} ∩ {q : ℝ × ℝ | q.1 = 0 ∧ |q.2| ≤ 1} = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, -⟩, hx, -⟩; exact ⟨hx, hy⟩
    · rintro ⟨rfl, rfl⟩; simp
  refine ⟨pos, arc, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pos] at hij ⊢ <;> norm_num at hij
  · intro e he
    rcases hmem e he with rfl | rfl
    · refine ⟨by rw [ha1]; fun_prop, ?_, ⟨0, 1, rfl, by simp [ha1, pos], by simp [ha1, pos]; norm_num⟩, ?_⟩
      · rw [ha1]; intro t _ u _ htu
        simp only [Prod.mk.injEq, and_true] at htu; linarith
      · intro w hw
        rw [hA] at hw
        fin_cases w <;> simp [pos] at hw ⊢
    · refine ⟨by rw [ha2]; fun_prop, ?_, ⟨2, 3, rfl, by simp [ha2, pos], by simp [ha2, pos]; norm_num⟩, ?_⟩
      · rw [ha2]; intro t _ u _ htu
        simp only [Prod.mk.injEq, true_and] at htu; linarith
      · intro w hw
        rw [hB] at hw
        fin_cases w <;> simp [pos] at hw ⊢
  · intro e he f hf hef
    rcases hmem e he with rfl | rfl <;> rcases hmem f hf with rfl | rfl
    · exact absurd rfl hef
    · exact ⟨(0, 0), by rw [hA, hB, hAB], Or.inr (by rw [hA, hB]; exact is_proper_crossing_at_axes)⟩
    · exact ⟨(0, 0), by rw [hA, hB, Set.inter_comm, hAB],
        Or.inr (by rw [hA, hB]; exact is_proper_crossing_at_symm is_proper_crossing_at_axes)⟩
    · exact absurd rfl hef
