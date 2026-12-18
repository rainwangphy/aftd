import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.WeightedSatFormulaWeight

/-!
# max_sat_weight_as_sum

Topic: approximation   Node: 299b7845d4a0

Provenance: helper lemma. For OP-2621 on the basic SDP ratio, arXiv:2611.38240, Section 2, Figure 1.

For any formula F and Boolean assignment σ, its satisfied weight is the sum over indices j of the clause weight if at some position the assigned variable value equals the literal sign, and zero otherwise.
-/

theorem max_sat_weight_as_sum {n : ℕ} (F : List (WeightedSatClause n)) (σ : Fin n → Bool) :
    weighted_sat_formula_weight F σ = ∑ j : Fin F.length,
      if ∃ r : Fin (F.get j).lits.length, σ ((F.get j).lits.get r).1 = ((F.get j).lits.get r).2
      then (F.get j).weight else 0 := by
  classical
  let f := fun C : WeightedSatClause n =>
    if C.lits.any (fun l => σ l.1 == l.2) then C.weight else (0 : ℝ)
  have h : (List.ofFn (fun j => f (F.get j))).sum = (F.map f).sum := by
    change (List.ofFn (f ∘ F.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [List.sum_ofFn] at h
  change (F.map f).sum = _
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  have e : ((F.get j).lits.any (fun l => σ l.1 == l.2)) = true ↔
      ∃ r : Fin (F.get j).lits.length, σ ((F.get j).lits.get r).1 = ((F.get j).lits.get r).2 := by
    simp only [List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨l, hl, hs⟩
      obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hl
      exact ⟨r, hs⟩
    · rintro ⟨r, hr⟩
      exact ⟨_, List.get_mem _ r, hr⟩
  simp only [f, e]
