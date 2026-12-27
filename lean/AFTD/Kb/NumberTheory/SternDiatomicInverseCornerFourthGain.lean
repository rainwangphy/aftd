import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthRowGain
import AFTD.Kb.NumberTheory.SternDiatomicExtraMomentBit
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic

/-!
# stern_diatomic_inverse_corner_fourth_gain

Topic: elementary_number_theory   Node: cb9b86fda643

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Higher differences of the inverse corner controlling zeros on rays.

For natural m and a≥8, let C(u) be DiatomicBatch.corner 10 m u, the leading two by two inverse corner at order 8·2^u·(m+1) modulo 2048. The fourth differences with step two at a of its entries 00,01,11 are divisible by 2^9,2^9,2^10, respectively.
-/

namespace DiatomicLong
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
lemma FourthC : check 9 (transfer 10 4 4 true true) = true := by decide +kernel
end DiatomicLong

theorem stern_diatomic_inverse_corner_fourth_gain (m a : ℕ) (ha : 8≤a) :
    let C := fun i j : Fin 2 => fun u : ℕ => DiatomicBatch.corner 10 m u i j
    (2:ZMod 2048)^9 ∣ (fwdDiff (2:ℕ))^[4] (C 0 0) a ∧
    (2:ZMod 2048)^9 ∣ (fwdDiff (2:ℕ))^[4] (C 0 1) a ∧
    (2:ZMod 2048)^10 ∣ (fwdDiff (2:ℕ))^[4] (C 1 1) a := by
  have r := stern_diatomic_inverse_corner_fourth_row_gain m a ha
  refine ⟨r.1,r.2,?_⟩
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le' (show 4≤a by omega)
  exact DiatomicLong.applied m b 4 9 4 true true (by omega) (by decide) DiatomicLong.FourthC
