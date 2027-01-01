import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ApsShare

/-!
# aps_share_zero

Topic: fair_division   Node: b34945a92af0

Provenance: helper lemma. folklore

For any finite nonempty set of items M and nonnegative entitlement b, the AnyPrice share of the constant zero valuation is 0.
-/

/-- The AnyPrice share of the identically zero valuation is 0 for any nonnegative entitlement. -/
lemma aps_share_zero {M : Type} [Fintype M] [Nonempty M] (b : ℝ) (hb : 0 ≤ b) :
    aps_share (fun (_ : Finset M) => (0 : ℝ)) b = 0 := by
  classical
  unfold aps_share
  have h_inner : ∀ (p : {p : M → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}),
      (⨆ (S : {S : Finset M // ∑ e ∈ S, p.1 e ≤ b}), (fun (_ : Finset M) => (0 : ℝ)) S.1) = 0 := by
    intro p
    have : Nonempty {S : Finset M // ∑ e ∈ S, p.1 e ≤ b} := ⟨⟨∅, by simp [hb]⟩⟩
    exact ciSup_const
  simp_rw [h_inner]
  have : Nonempty {p : M → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1} := by
    inhabit M
    let m0 : M := default
    let p : M → ℝ := fun e => if e = m0 then 1 else 0
    have hp_nonneg : ∀ e, 0 ≤ p e := by
      intro e
      dsimp [p]
      split_ifs <;> linarith
    have hp_sum : ∑ e, p e = 1 := by
      dsimp [p]
      simp
    exact ⟨⟨p, hp_nonneg, hp_sum⟩⟩
  exact ciInf_const
