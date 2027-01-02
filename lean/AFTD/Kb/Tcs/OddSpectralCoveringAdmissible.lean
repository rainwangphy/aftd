import AFTD.Prelude
import AFTD.Kb.Tcs.OddCoveringDelta
import AFTD.Kb.Tcs.OddCoveringJ0

/-!
# odd_spectral_covering_admissible

Topic: information   Node: dd42e51ee876

Provenance: formalization of a published result. Source: arXiv:2612.49172 Sec. 8 & Cor. 11

A parameter tuple (q, n, mu) is admissible for the odd spectral covering bound if q and n are positive even integers, mu is an odd integer with 1 <= mu < L, the complement size |P| = q^n * (1 - rho) is an integer for density rho = (mu*L + 1)/(L^2 - delta^2), and q^(j0 - 1) divides |P|.
-/

/-- Divisibility and parity conditions for existence of an odd-multiplicity spectral covering code. -/
def odd_spectral_covering_admissible (q n μ : ℕ) : Prop :=
  let L := 1 + n * (q - 1)
  let δ := odd_covering_delta q n
  let j0 := odd_covering_j0 q n
  0 < q ∧ q % 2 = 0 ∧
  0 < n ∧ n % 2 = 0 ∧
  1 ≤ μ ∧ μ % 2 = 1 ∧ μ < L ∧
  (L ^ 2 - δ ^ 2 ∣ q ^ n * (L * (L - μ) - δ ^ 2 - 1)) ∧
  (q ^ (j0 - 1) ∣ (q ^ n * (L * (L - μ) - δ ^ 2 - 1)) / (L ^ 2 - δ ^ 2))
