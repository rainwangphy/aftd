import AFTD.Prelude

/-!
# sequential_calibration_play

Topic: online_algorithms   Node: b54eb273798f

Provenance: helper lemma. OP-3720. Computational model for the efficiency question in arXiv:2612.20611 Sections 2 and 6. Rational reports, a finite random tape and the encoding conventions are choices made here.

Public history of t simultaneous rounds, newest first, starting empty. Each round the forecaster F receives the horizon T, the same private tape r and the previous outcomes newest first. It can reconstruct its earlier forecasts from those data. The adversary A sees every previous report and outcome, without access to the current report or tape.
-/

def sequential_calibration_play (F : ℕ → List Bool → List Bool → ℚ)
    (T : ℕ) (r : List Bool) (A : List (ℚ × Bool) → Bool) (t : ℕ) : List (ℚ × Bool) := Nat.rec (motive := fun _ => List (ℚ × Bool)) []
    (fun _ H => (F T r (H.map Prod.snd), A H) :: H) t
