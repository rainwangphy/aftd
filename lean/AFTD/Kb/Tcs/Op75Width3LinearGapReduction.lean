import AFTD.Prelude
import AFTD.Kb.Tcs.Op75SubsetCompilerLinearTime
import AFTD.Kb.Tcs.Op75CompactNetworkGap
import AFTD.Kb.Tcs.Op75SubsetCompilerFunctionCorrect
import AFTD.Kb.Tcs.ReluWidth3LanguageMemIff
import AFTD.Kb.Tcs.Op75SubsetLanguage
import AFTD.Kb.Tcs.Op75SubsetCompilerFunction
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.ReluNetworkHasUnitIntervalZero
import AFTD.Kb.Tcs.Op75ParseSubset
import AFTD.Kb.Tcs.Op75CompactNetwork
import AFTD.Kb.Tcs.ReluWidth3UnitIntervalZeroLanguage
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.EvalNetwork

/-!
# op75_width3_linear_gap_reduction

Topic: np_completeness   Node: 742aec3ead2a

Provenance: original. Related work: OP-75, arXiv:2610.06092, Theorem 5.8 and Remark 5.15. The paper gives a gap reduction at width four on the full interval. The earlier op75_compact_network_subset_sum gives a pointwise equivalence at width three.

There exist a map f from Boolean words to Boolean words, natural numbers a and b, and a machine M of Mathlib type “Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f” whose time polynomial M.time equals Polynomial.C a * Polynomial.X + Polynomial.C b. For each Boolean word w there exists a width-three network net whose canonical encoding is f w. The word w belongs to op75_subset_language exactly when this network has a zero on the closed unit interval, and if w does not belong to op75_subset_language then 1 ≤ evalNetwork net x at every real x in the closed unit interval.
-/

theorem op75_width3_linear_gap_reduction :
    ∃ (f : List Bool → List Bool) (a b : ℕ)
      (M : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) f),
      M.time = Polynomial.C a * Polynomial.X + Polynomial.C b ∧
      ∀ w : List Bool, ∃ net : ReLUNetwork 3, f w = relu_network3_encode net ∧
        (w ∈ op75_subset_language ↔ relu_network_has_unit_interval_zero net) ∧
        (w ∉ op75_subset_language → ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ evalNetwork net x) := by
  obtain ⟨a,b,M,hM⟩ := op75_subset_compiler_linear_time
  refine ⟨op75_subset_compiler_function,a,b,M,hM,?_⟩
  intro w
  obtain ⟨as,t,he⟩ : ∃ (as : List ℕ) (t : ℕ),
      op75_subset_compiler_function w = relu_network3_encode (op75_compact_network as t) := by
    unfold op75_subset_compiler_function
    cases hp : op75_parse_subset w with
    | none => exact ⟨[], 1, rfl⟩
    | some val =>
      rcases val with ⟨as,t⟩
      exact ⟨as,t,rfl⟩
  have hw := op75_subset_compiler_function_correct w
  rw [he, relu_width3_language_mem_iff] at hw
  exact ⟨_,he,hw,fun h => op75_compact_network_gap as t (mt hw.mpr h)⟩
