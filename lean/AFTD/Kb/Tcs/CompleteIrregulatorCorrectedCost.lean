import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteIrregulatorFeasible
import AFTD.Kb.Tcs.CompleteIrregulatorClosedMinimum

/-!
# complete_irregulator_corrected_cost

Topic: graphs   Node: 9ce184c89e2f

Provenance: helper lemma. Apply the explicit minimum for OP-4228 to the correction conditions in arXiv:2612.33060, Theorem 1.

Take natural t, D, B with positive t, D > 2t and B of the same parity as tD. Suppose q is the least feasible weight. A natural correction e may be nonzero only if B+q is even and every feasible pair of weight q has second entry zero. Then floor((B+q+1)/2)+e equals floor((B+R+1−3(t−1))/2) for R the integer square root of 4(tD+(2t−1)(t−1))−1.
-/

theorem complete_irregulator_corrected_cost (t D B q e : ℕ) (ht : 1 ≤ t) (hd : 2 * t < D)
    (hb : B % 2 = t * D % 2)
    (hq : IsLeast {k : ℕ | complete_irregulator_feasible t D k} q)
    (he : e ≠ 0 → (B + q) % 2 = 0 ∧
      ∀ x y : ℕ, x + 2 * y = q →
        t * D + (x + 2 * y) + x ^ 2 + y ^ 2 ≤ 2 * t * (x + y) + (x + y) ^ 2 → y = 0) :
    (B + q + 1) / 2 + e =
      (B + Nat.sqrt (4 * (t * D + (2 * t - 1) * (t - 1)) - 1) + 1 - 3 * (t - 1)) / 2 := by
  obtain ⟨hl, x, y, hy, hf, hm⟩ := complete_irregulator_closed_minimum t D B ht hd hb
  have hlo := hl q hq.1
  have hu : q ≤ x + 2 * y := by
    apply hq.2
    exact show complete_irregulator_feasible t D (x + 2*y) from
      ⟨x, y, 0, fun _ => 0, by simp, by simpa using hf⟩
  have hz : e = 0 := by
    by_contra h
    obtain ⟨hp, huniq⟩ := he h
    exact (Nat.ne_of_gt hy) (huniq x y (by omega) hf)
  omega
