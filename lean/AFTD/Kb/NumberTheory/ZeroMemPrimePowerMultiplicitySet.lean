import AFTD.Prelude
import AFTD.Kb.NumberTheory.PrimePowerMultiplicitySet

/-!
# zero_mem_prime_power_multiplicity_set

Topic: elementary_number_theory   Node: 9c3db7d1d867

Provenance: helper lemma. arXiv:2612.49489 Theorem 1.2

For any prime p, integer k ≥ 1, and set S ⊆ ℕ, zero belongs to the prime power multiplicity set T = prime_power_multiplicity_set p k S.
-/

/-- Zero belongs to the multiplicity set for any union of gcd classes modulo a prime power. -/
lemma zero_mem_prime_power_multiplicity_set (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (S : Set ℕ) :
    0 ∈ prime_power_multiplicity_set p k S := by
  have _ := hk
  dsimp [prime_power_multiplicity_set]
  refine ⟨fun i _ _ => by simp, fun _ => Nat.pow_pos hp.pos⟩
