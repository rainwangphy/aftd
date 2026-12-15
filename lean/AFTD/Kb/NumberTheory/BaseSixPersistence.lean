import AFTD.Prelude
import AFTD.Kb.NumberTheory.BaseSixDigitProduct

/-!
# base_six_persistence

Topic: elementary_number_theory   Node: 41ba0c6a35cc

Provenance: formalization of a published result. Source: arXiv:2612.17578 Section 2

The base-six multiplicative persistence P_6(n) is the minimal number of iterations of the digit product function required to reach a single-digit value (less than 6).
-/

/-- Base-six multiplicative persistence P_6(n) = min { j ≥ 0 : f_6^j(n) < 6 }. -/
noncomputable def base_six_persistence (n : ℕ) : ℕ := sInf { j : ℕ | (base_six_digit_product^[j] n) < 6 }
