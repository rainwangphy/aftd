import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058Sun

/-!
# op1058_sun_edist_le_two

Topic: graphs   Node: da4112e7a9af

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

All three-sun distances are at most two.
-/

theorem op1058_sun_edist_le_two (a b : Fin 3 × Bool) :
    op1058_sun.edist a b ≤ 2 := by
  obtain ⟨i, hai, hib⟩ :=
    (show ∀ j k : Fin 3, ∃ i, j ≠ i ∧ i ≠ k by decide) a.1 b.1
  have ha : op1058_sun.Adj a (i, false) := ⟨hai, Or.inr rfl⟩
  have hb : op1058_sun.Adj (i, false) b := ⟨hib, Or.inl rfl⟩
  have h := op1058_sun.edist_triangle (u := a) (v := (i, false)) (w := b)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha, SimpleGraph.edist_eq_one_iff_adj.mpr hb] at h
  exact h
