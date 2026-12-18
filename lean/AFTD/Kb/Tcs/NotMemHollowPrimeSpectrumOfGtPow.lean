import AFTD.Prelude
import AFTD.Kb.Tcs.HollowPrimeSpectrum
import AFTD.Kb.Tcs.IsPHollow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_mem_hollow_prime_spectrum_of_gt_pow

Topic: combinatorics   Node: e1ba011cd429

Provenance: helper lemma. arXiv:2612.26343, Sec. 1

For any prime number p, dimension t, and natural number N, if p^t < N, then p does not belong to the prime spectrum S_{N,t}.
-/

/-- A prime p cannot belong to S_{N,t} if the total number of points p^t in (Fin t → ZMod p) is strictly less than N. -/
theorem not_mem_hollow_prime_spectrum_of_gt_pow (p : ℕ) (hp : Nat.Prime p) (t : ℕ) {N : ℕ} (hN : p ^ t < N) : p ∉ hollow_prime_spectrum N t := by
  intro h
  rcases h with ⟨-, S, -, hS⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : S.card ≤ p ^ t := by
    calc S.card ≤ Fintype.card (Fin t → ZMod p) := Finset.card_le_univ S
    _ = p ^ t := by simp
  linarith
