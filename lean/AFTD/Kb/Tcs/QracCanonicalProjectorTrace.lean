import AFTD.Prelude
import AFTD.Kb.Tcs.QracCanonicalProjector
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCliffordGenerator

/-!
# qrac_canonical_projector_trace

Topic: quantum   Node: 6ec681f033c6

Provenance: helper lemma. Sanity lemma for qrac_canonical_projector; arXiv:2612.05055 Section 2.3.1 (rank P_0 = N/2).

For every n ≥ 1, the trace of qrac_canonical_projector n is the complex number 2^(n−1).
-/

theorem qrac_canonical_projector_trace (n : ℕ) (hn : 1 ≤ n) :
    (qrac_canonical_projector n).trace = ((2:ℂ))^(n-1) := by
  have hT : ∀ i : Fin n, (qrac_clifford_generator n i).trace = 0 := by
    intro i
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro x _
    rw [Matrix.diag_apply, QracCanon.gen_apply, if_neg]
    intro h
    have := congrFun h i
    simp at this
  unfold qrac_canonical_projector
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    Finset.sum_eq_zero (fun i _ => hT i), Matrix.trace_one]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ]
  ring
