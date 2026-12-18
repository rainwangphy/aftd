import AFTD.Prelude
import AFTD.Kb.Tcs.SequentialCalibrationError
import AFTD.Kb.Tcs.SequentialCalibrationPlay

/-!
# sequential_calibration_mean

Topic: online_algorithms   Node: 308ab17fd87d

Provenance: helper lemma. OP-3720. Computational model for the efficiency question in arXiv:2612.20611 Sections 2 and 6. Rational reports, a finite random tape and the encoding conventions are choices made here.

Expected unnormalized calibration error after T rounds against the deterministic public-history adversary A, averaging over a uniform private tape of k bits sampled once and reused throughout play.
-/

noncomputable def sequential_calibration_mean (F : ℕ → List Bool → List Bool → ℚ)
    (T k : ℕ) (A : List (ℚ × Bool) → Bool) : ℝ := (∑ r : Fin k → Bool,
    sequential_calibration_error (sequential_calibration_play F T (List.ofFn r) A T)) / (2:ℝ)^k
