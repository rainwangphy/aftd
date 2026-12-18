import AFTD.Prelude
import AFTD.Kb.Tcs.HollowPrimeSpectrum
import AFTD.Kb.Tcs.IsPHollow

/-!
# prime_mem_hollow_prime_spectrum_one

Topic: combinatorics   Node: 39b0a3fe74ab

Provenance: helper lemma. arXiv:2612.26343, Sec. 1

For every prime number p and every dimension t, p belongs to the prime spectrum S_{1,t}.
-/

/-- Every prime p belongs to S_{1,t} since any singleton subset is p-hollow. -/
theorem prime_mem_hollow_prime_spectrum_one (p : ℕ) (hp : Nat.Prime p) (t : ℕ) : p ∈ hollow_prime_spectrum 1 t := by
  refine ⟨hp, {0}, fun x hx _ i j => ?_, by simp⟩
  exact (Finset.mem_singleton.mp (hx i)).trans (Finset.mem_singleton.mp (hx j)).symm
