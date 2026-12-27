import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthGain
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthRowGain
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic

/-!
# stern_diatomic_inverse_corner_eighth_gain

Topic: elementary_number_theory   Node: 8161f024c0cc

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Higher differences of the inverse corner controlling zeros on rays.

For natural m and a≥9, let C(u) be DiatomicBatch.corner 10 m u, the leading two by two inverse corner at order 8·2^u·(m+1) modulo 2048. The eighth differences with step two at a of its entries 00,01,11 are divisible by 2^9,2^9,2^11, respectively.
-/

namespace DiatomicLong
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
lemma FifthC : check 10 (transfer 10 5 5 true true) = true := by decide +kernel
lemma more (f : ℕ → R) (b : R) (k i : ℕ)
    (h : ∀ a, i≤a → b ∣ (fwdDiff (2:ℕ))^[k] f a)
    (t : ℕ) (ht : k≤t) : ∀ a, i≤a → b ∣ (fwdDiff (2:ℕ))^[t] f a := by
  induction t,ht using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    intro a ha
    rw [Function.iterate_succ_apply', fwdDiff]
    exact dvd_sub (ih _ (by omega)) (ih _ ha)
end DiatomicLong

theorem stern_diatomic_inverse_corner_eighth_gain (m a : ℕ) (ha : 9≤a) :
    let C := fun i j : Fin 2 => fun u : ℕ => DiatomicBatch.corner 10 m u i j
    (2:ZMod 2048)^9 ∣ (fwdDiff (2:ℕ))^[8] (C 0 0) a ∧
    (2:ZMod 2048)^9 ∣ (fwdDiff (2:ℕ))^[8] (C 0 1) a ∧
    (2:ZMod 2048)^11 ∣ (fwdDiff (2:ℕ))^[8] (C 1 1) a := by
  let C := fun i j : Fin 2 => fun u : ℕ => DiatomicBatch.corner 10 m u i j
  have g (u : ℕ) (hu : 9≤u) := stern_diatomic_inverse_corner_fourth_gain m u (by omega)
  refine ⟨DiatomicLong.more (C 0 0) _ 4 9 (fun u hu => (g u hu).1) 8 (by decide) a ha,
    DiatomicLong.more (C 0 1) _ 4 9 (fun u hu => (g u hu).2.1) 8 (by decide) a ha,
    DiatomicLong.more (C 1 1) _ 5 9 ?_ 8 (by decide) a ha⟩
  intro u hu
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le' (show 5≤u by omega)
  exact DiatomicLong.applied m b 5 10 5 true true (by omega) (by decide) DiatomicLong.FifthC
