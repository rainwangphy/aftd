import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileExistsRadius
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_radius_values

Topic: information   Node: 40d34ced4635

Provenance: helper lemma. OP-4255, intermediate alphabet cut law for coloring profiles, motivated by arXiv:2612.29650 §VI. Uses the deletion method of OP-3937.

At an independence radius r the profile has subset values W satisfying the vertex deletion recurrence, equal to one on the empty set and zero on the alphabet. Each W(A) is nonnegative and at most exp(−|A|r).
-/

theorem coloring_profile_radius_values {q : ℕ} (F : Finset (Finset (Fin q))) {r : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph F) r) :
    ∃ W : Finset (Fin q) → ℝ, W ∅ = 1 ∧ W Finset.univ = 0 ∧ (∀ A, 0 ≤ W A) ∧
      (∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - r * W (A \ (F.filter (fun I => x ∈ I)).biUnion id)) ∧
      ∀ A, W A ≤ Real.exp (-((A.card : ℝ)*r)) := by
  have hq : 0 < q := by
    by_contra! h
    obtain ⟨W,hw,he,_⟩ := coloring_profile_indep_recurrence F r
    have e : (Finset.univ : Finset (Fin q)) = ∅ := Finset.card_eq_zero.mp (by simp [show q=0 by omega])
    have ee := hw.trans hr.2.1
    rw [e,he] at ee
    exact one_ne_zero ee
  obtain ⟨s,hs,hv⟩ := AlphRoots.first hq F
  rcases lt_trichotomy s r with lt|rfl|gt
  · exact ((hr.2.2 s hs.1.le lt).ne' hs.2.1).elim
  · exact hv
  · exact ((hs.2.2 r hr.1.le gt).ne' hr.2.1).elim
