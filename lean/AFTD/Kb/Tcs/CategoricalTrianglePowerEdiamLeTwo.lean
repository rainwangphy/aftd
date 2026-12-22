import AFTD.Prelude
import AFTD.Kb.Tcs.CategoricalTrianglePower
import AFTD.Kb.Tcs.C

/-!
# categorical_triangle_power_ediam_le_two

Topic: graphs   Node: cd3e12746518

Provenance: helper lemma. arXiv:2612.30951, '3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning', Section 4

For every natural number k, the categorical power graph categorical_triangle_power k has extended diameter at most 2.
-/

lemma categorical_triangle_power_ediam_le_two_exists_third (a b : Fin 3) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  revert a b
  decide

/-- The categorical power graph of the triangle has extended diameter at most 2. -/
theorem categorical_triangle_power_ediam_le_two (k : ℕ) :
    (categorical_triangle_power k).ediam ≤ 2 := by
  apply SimpleGraph.ediam_le_of_edist_le
  intro u v
  let w : (Fin k → Fin 3) → Fin 3 := fun f =>
    (categorical_triangle_power_ediam_le_two_exists_third (u f) (v f)).choose
  have hw (f : Fin k → Fin 3) :=
    (categorical_triangle_power_ediam_le_two_exists_third (u f) (v f)).choose_spec
  have h1 : (categorical_triangle_power k).Adj u w := by
    refine ⟨?_, fun f => (hw f).1.symm⟩
    intro huw
    have f0 : Fin k → Fin 3 := fun _ => 0
    have := congr_fun huw f0
    exact (hw f0).1.symm this
  have h2 : (categorical_triangle_power k).Adj w v := by
    refine ⟨?_, fun f => (hw f).2⟩
    intro hwv
    have f0 : Fin k → Fin 3 := fun _ => 0
    have := congr_fun hwv f0
    exact (hw f0).2 this
  have d1 : (categorical_triangle_power k).edist u w = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr h1
  have d2 : (categorical_triangle_power k).edist w v = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr h2
  have h_tri : (categorical_triangle_power k).edist u v ≤
      (categorical_triangle_power k).edist u w + (categorical_triangle_power k).edist w v :=
    SimpleGraph.edist_triangle
  rw [d1, d2] at h_tri
  exact h_tri
