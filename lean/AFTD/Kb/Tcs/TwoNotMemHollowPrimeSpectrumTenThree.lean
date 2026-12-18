import AFTD.Prelude
import AFTD.Kb.Tcs.HollowPrimeSpectrum
import AFTD.Kb.Tcs.NotMemHollowPrimeSpectrumOfGtPow

/-!
# two_not_mem_hollow_prime_spectrum_ten_three

Topic: combinatorics   Node: 2631ddf3a836

Provenance: formalization of a published result. Source: arXiv:2612.26343, Sec. 6

The prime 2 does not belong to the dimension-three prime spectrum S_{10,3}.
-/

/-- The prime 2 is not in S_{10,3} because (Fin 3 → ZMod 2) has only 8 elements. -/
theorem two_not_mem_hollow_prime_spectrum_ten_three : 2 ∉ hollow_prime_spectrum 10 3 :=
  not_mem_hollow_prime_spectrum_of_gt_pow 2 Nat.prime_two 3 (by decide)
