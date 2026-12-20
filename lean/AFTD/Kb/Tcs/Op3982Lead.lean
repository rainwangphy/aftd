import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982WinProb

/-!
# op_3982_lead

Topic: combinatorics   Node: 58c673637a94

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Score lead of A against B at length n: win_prob n B A minus win_prob n A B.
-/

/-- Score lead sequence of A against B, extracted verbatim from the target statement's `lead`. -/
noncomputable def op_3982_lead {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ} (p : α → ℝ) (A B : Fin ℓ → α) (n : ℕ) : ℝ := op_3982_win_prob p n B A - op_3982_win_prob p n A B
