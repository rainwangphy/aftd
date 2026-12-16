import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData

/-!
# lu_split_prime_two_fifths

Topic: graphs   Node: 3e05b7bce159

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

Strengthen the constant in lu_split_prime_supply to 2/5. In odd characteristic for K nonzero, 2≤j≤n and q^⌊j/2⌋≥100n the number of monic degree-j irreducibles with two distinct roots modulo them is at least 2q^j/(5j). Use the same upper_roots lemma and the lower side of lu_degree_prime_root_estimate, keeping the numerical slack.
-/

open Polynomial LUCover in
theorem lu_split_prime_two_fifths {F : Type} [Field F] [Finite F] {K : F} {n j : ℕ}
    (h2 : (2:F)≠0) (hk : K≠0) (hj : 2≤j) (hn : j≤n)
    (field : 100*n≤Nat.card F^(j/2)) :
    2*Nat.card F^j ≤ 5*j*(splitPrimes n K j).card := by
  open Finset LUCount LUPoly in
  let q : ℝ := Nat.card F
  let M := q^(j/2)
  have x : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have q1 : 1 ≤ q := by unfold q; linarith [q2 F]
  have hq0 : 0 ≤ q^j := by positivity
  have hM0 : 0 < M := by unfold M; positivity
  have h100 : 100 * (n:ℝ) ≤ M := by unfold M q; exact_mod_cast field
  have hMsq : M^2 ≤ q^j := by
    unfold M
    rw [←pow_mul]
    exact pow_le_pow_right₀ q1 (by omega)
  have h1 : 2 * (n:ℝ) * M ≤ q^j / 50 := by nlinarith
  have h3 : (n:ℝ) * (n:ℝ) ≤ q^j / 10000 := by nlinarith
  have hxy : (n:ℝ) / M ≤ 1 / 100 := by
    rw [div_le_iff₀ hM0]
    linarith
  have hq' : 0 ≤ 3 * q^j := by positivity
  have h2' : 3 * (n:ℝ) / M * q^j ≤ 3 * q^j / 100 := by
    calc 3 * (n:ℝ) / M * q^j = ((n:ℝ) / M) * (3 * q^j) := by ring
    _ ≤ (1 / 100) * (3 * q^j) := mul_le_mul_of_nonneg_right hxy hq'
    _ = 3 * q^j / 100 := by ring
  have u : 2 * (n:ℝ) * M + 3 * (n:ℝ) / M * q^j + (n:ℝ) * (n:ℝ) ≤ q^j / 5 := by linarith
  have h := (abs_le.mp (lu_degree_prime_root_estimate h2 hk (show 0<n by omega) hj)).1
  have e := mul_le_mul_of_nonneg_left (upper_roots hk (show 0<n by omega) j) (Nat.cast_nonneg (α:=ℝ) j)
  have t : (j:ℝ) ≤ n := by exact_mod_cast hn
  have v : 2 * q^j ≤ 5 * (j:ℝ) * (splitPrimes n K j).card := by
    have w := mul_le_mul_of_nonneg_right t (show 0 ≤ M by unfold M; positivity)
    have y := mul_le_mul_of_nonneg_right t x.le
    unfold M q at *
    linarith only [u, h, e, w, y]
  unfold q at v
  exact_mod_cast v
