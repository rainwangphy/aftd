import AFTD.Prelude
import AFTD.Kb.Tcs.NotCanCertifyNoiselessCodesZero
import AFTD.Kb.Tcs.NotCanCertifyNoiselessCodesOne
import AFTD.Kb.Tcs.CanCertifyNoiselessCodes

/-!
# can_certify_noiseless_codes_ge_two

Topic: quantum   Node: d15df102c2a5

Provenance: original. Related work: arXiv:2610.37347 Discussion and outlook, paragraph 3

If a family of k binary measurements on C^d certifies noiseless quantum codes, then k is at least 2.
-/

/-- Any family of binary measurements certifying noiseless quantum codes on C^d has cardinality at least 2. -/
theorem can_certify_noiseless_codes_ge_two {d k : ℕ} (h : can_certify_noiseless_codes d k) : 2 ≤ k := by
  by_contra! h_lt
  interval_cases k
  · exact not_can_certify_noiseless_codes_zero d h
  · exact not_can_certify_noiseless_codes_one d h
