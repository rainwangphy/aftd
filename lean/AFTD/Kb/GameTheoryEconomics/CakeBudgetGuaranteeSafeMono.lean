import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol

/-!
# cake_budget_guarantee_safe_mono

Topic: fair_division   Node: 61a352022351

Provenance: helper lemma. step towards cake_cut_minimax_threshold

If a deterministic Robertson-Webb protocol p satisfies the safe budget guarantee with safe = true for measures μ, error ε, cap C, and budget predicate P, then it also satisfies the unsafe budget guarantee with safe = false.
-/

/-- Relaxing the safety flag from true to false preserves the budget guarantee of a deterministic Robertson-Webb protocol on any measure profile. -/
theorem cake_budget_guarantee_safe_mono {n : ℕ} (ε : ℝ) (C : WithTop ℕ)
    (μ : Fin n → MeasureTheory.Measure ℝ) (p : RwCakeProtocol n) (P : ℕ → ℕ → Prop)
    (h : cake_budget_guarantee ε C true μ p P) :
    cake_budget_guarantee ε C false μ p P := by
  induction p generalizing P with
  | leaf k t o => exact h
  | eval i x y next ih =>
    rw [cake_budget_guarantee] at h ⊢
    exact ih _ _ h
  | cut i x a next ih =>
    rw [cake_budget_guarantee] at h ⊢
    exact ⟨by simp,
      fun y hy hy' e => ih (some y) _ (h.2.1 y hy hy' e),
      fun unavailable => ih none _ (h.2.2 unavailable)⟩
