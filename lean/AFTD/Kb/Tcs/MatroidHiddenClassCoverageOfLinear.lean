import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidFullFiberOracleRealization
import AFTD.Kb.Tcs.MatroidHiddenClassCoverageLinear
import AFTD.Kb.Tcs.MatroidConnectednessQueryLe
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidConnected
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval
import AFTD.Kb.Tcs.MatroidIndepQueryTree

/-!
# matroid_hidden_class_coverage_of_linear

Topic: algorithms   Node: 25ac7455eb38

Provenance: helper lemma. https://arxiv.org/abs/2611.23624, Section 3 and the open deterministic decision question OP-1998.

A uniform linear deterministic independence-query algorithm for connectedness on arbitrary finite matroids implies the uniform linear hidden-class coverage bound.
-/

theorem matroid_hidden_class_coverage_of_linear
    (h : ∃ C : ℕ, ∀ n : ℕ, matroid_connectedness_query_le n (C*n)) :
    matroid_hidden_class_coverage_linear := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n k hk => ?_⟩
  obtain ⟨T, hd, hT⟩ := hC n
  refine ⟨T, hd, fun g o hs ho => ?_⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨M, he, hi, hc⟩ := matroid_full_fiber_oracle_realization g hs
  exact (hT M he o (fun Q => (ho Q).trans (hi (Q : Set (Fin n))).symm)).trans hc
