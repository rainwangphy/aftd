import AFTD.Prelude
import AFTD.Kb.Tcs.IsJointlyMeasurableOn
import AFTD.Kb.Tcs.CertifiesNoiselessCodes
import AFTD.Kb.Tcs.CanCertifyNoiselessCodes

/-!
# not_can_certify_noiseless_codes_zero

Topic: quantum   Node: 493038850a53

Provenance: original. Related work: arXiv:2610.37347 Discussion and outlook, paragraph 3

For any dimension d, a family of zero binary measurements cannot certify noiseless quantum codes, so ¬ can_certify_noiseless_codes d 0 holds.
-/

/-- For any dimension d, a family of 0 binary measurements cannot certify noiseless quantum codes. -/
theorem not_can_certify_noiseless_codes_zero (d : ℕ) : ¬ can_certify_noiseless_codes d 0 := by
  intro h
  rcases h with ⟨M, s_max, hs_max, hpos, hjm, -⟩
  have hs_max_in : s_max ∈ Set.Icc 0 s_max := ⟨by linarith, le_refl _⟩
  have hjm_smax := (hjm s_max hs_max_in).mp
  have hjm_holds : is_jointly_measurable_on (M s_max) 1 := by
    use fun _ => 1
    refine ⟨?_, ?_, ?_⟩
    · intro _
      let _ : PartialOrder ℂ := Complex.partialOrder
      let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
      exact Matrix.PosSemidef.one
    · simp
    · intro j
      exact Fin.elim0 j
  have h_le := hjm_smax hjm_holds
  linarith
