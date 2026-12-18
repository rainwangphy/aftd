import AFTD.Prelude
import AFTD.Kb.Tcs.SequentialCalibrationPlay
import AFTD.Kb.Tcs.IsPolytimeCalibrationForecaster
import AFTD.Kb.Tcs.ReluEncodeRat

/-!
# sequential_calibration_play_valid

Topic: online_algorithms   Node: e82c51426820

Provenance: helper lemma. Supporting lemma for OP-3720, sequential calibration model of arXiv:2612.20611 Sections 2 and 6 using rational reports and private bits.

For a polynomial-time forecaster with tape length p(T) and any adversary, the public history at t ≤ T has length t and every report lies in the closed rational unit interval.
-/

theorem sequential_calibration_play_valid {p : Polynomial ℕ}
    {F : ℕ → List Bool → List Bool → ℚ} (hf : is_polytime_calibration_forecaster p F)
    (T : ℕ) (r : List Bool) (hr : r.length = p.eval T)
    (A : List (ℚ × Bool) → Bool) (t : ℕ) (ht : t ≤ T) :
    (sequential_calibration_play F T r A t).length = t ∧
      ∀ z ∈ sequential_calibration_play F T r A t, z.1 ∈ Set.Icc (0 : ℚ) 1 := by
  obtain ⟨_,_,_,_,_,out⟩ := hf
  induction t with
  | zero => exact ⟨rfl,by simp [sequential_calibration_play]⟩
  | succ t ih =>
    obtain ⟨len,valid⟩ := ih (by omega)
    let H := sequential_calibration_play F T r A t
    change ((F T r (H.map Prod.snd), A H) :: H).length = t+1 ∧
      ∀ z ∈ (F T r (H.map Prod.snd), A H) :: H, z.1 ∈ Set.Icc (0 : ℚ) 1
    refine ⟨congrArg Nat.succ len,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (out T r _ hr (by rw [List.length_map]; exact len.trans_lt ht)).1
    · exact valid z hz
