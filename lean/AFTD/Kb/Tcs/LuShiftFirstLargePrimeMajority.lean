import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuGirthUnitSlopeCoprime
import AFTD.Kb.Tcs.LuPooledEarlySplitMajority
import AFTD.Kb.Tcs.LuShiftLargePrimeDensity
import AFTD.Kb.Tcs.LuLargePrimePrefixBound
import AFTD.Kb.Tcs.LuLargePrimeMass
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.C

/-!
# lu_shift_first_large_prime_majority

Topic: graphs   Node: 316418240bae

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

Assume a finite field of order q≥5 with 2 and n nonzero, n≥3, d≥2, n²≤q^floor(d/2), and m=floor((n−1)/2)≥128(16d²+11). Even restricting the top layer to monic D with a prime factor of degree above m/2, more top states pass the first split than all lower states passing that split, pooled over nonzero K.
-/

namespace LUMass
open Polynomial Finset LUCount LUPoly LUMark LUGap Classical
variable {F : Type} [Field F] [Fintype F] {K : F} {n d r : ℕ}
noncomputable section

def markedPool (F : Type) [Field F] [Fintype F] (n r : ℕ) : ℕ :=
  ∑ K ∈ univ.erase (0:F), ∑ p ∈ bigPrimes F (compressedWidth n),
    ∑ E ∈ mons F (compressedWidth n-p.natDegree), (cutRoots n K r (E*p)).card

lemma charge (G H : F[X] → ℝ) (m : ℕ) (hl : ∀ D, H D ≤ G D) :
    marked G m - marked H m ≤ monicMass G m - monicMass H m := by
  have h := high_only (fun D => G D - H D) m (fun D => sub_nonneg.mpr (hl D))
  simp only [sum_sub_distrib,monicMass] at h
  exact h

lemma marked_loss (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hn3 : 3 ≤ n)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2)) (hr : 128*radius d ≤ compressedWidth n)
    (r : ℕ) :
    5 * prefixPool F n r true ≤
      2 * lu_pooled_survivor_count F n 0 + 5 * markedPool F n r := by
  rw [count_top h2 hn3,←lu_prefix_monic_mass h2 hn3,population,markedPool,
    mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro K hk
  let G := rootWeight n K (LUCount.c n)
  let H := fun D => ((cutRoots n K r D).card:ℝ)
  let m := compressedWidth n
  have e : 3*(amount n K (LUCount.c n) m:ℝ) ≤ 5*marked G m :=
    lu_shift_large_prime_density h2 hn (mem_erase.mp hk).1 _ hq hd hsize hr
      (by unfold m compressedWidth;omega)
  have u : ∀ D, H D ≤ G D := by
    intro D
    unfold H G rootWeight rho cutRoots
    exact_mod_cast card_filter_le .. 
  have t := charge G H m u
  have hg : monicMass G m = (amount n K (LUCount.c n) m:ℝ) := root_mass_eq ..
  have a : 5*monicMass H m ≤ 2*(amount n K (LUCount.c n) m:ℝ) + 5*marked H m := by
    linarith only [t,e,hg]
  unfold H m monicMass marked at a
  simp only [← Nat.cast_sum] at a
  exact_mod_cast a

end
end LUMass

open Finset LUMass LUMark LUGap LUPoly in
theorem lu_shift_first_large_prime_majority {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) {n d : ℕ} (hn : (n:F) ≠ 0) (hn3 : 3 ≤ n)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2)) (hr : 128*radius d ≤ compressedWidth n) :
    prefixPool F n 1 false < markedPool F n 1 := by
  classical
  have rad := (radii d).1
  have m : 0 < (compressedWidth n:ℝ)+7*radius d := by linarith
  have a : (Nat.card F:ℝ) ≥ 5 := by exact_mod_cast hq
  have g : 10*((compressedWidth n:ℝ)+7*radius d) <
      3*(((compressedWidth n:ℝ) - radius d)*((Nat.card F:ℝ)-1)) := by
    linarith only [rad,hr,mul_le_mul_of_nonneg_left a
      (show 0 ≤ (compressedWidth n:ℝ) - radius d by linarith)]
  have h : 10*lowPop F n < 3*lu_pooled_survivor_count F n 0 := by
    rw [count_top h2 hn3,lowPop,population,mul_sum,mul_sum]
    have hh (K : F) (hk : K ≠ 0) (hp : 0 < lowerSum n K) :
        10*lowerSum n K < 3*amount n K (LUCount.c n) (compressedWidth n) := by
      have h := compare_layers h2 hn hk hq hd hsize (show 2*radius d ≤ compressedWidth n by linarith)
      have v := dominates h m (10/3) (by linarith) (by exact_mod_cast hp)
      have w : 10*(lowerSum n K:ℝ) < 3*(amount n K (LUCount.c n) (compressedWidth n):ℝ) :=
        by linarith only [v]
      exact_mod_cast w
    apply sum_lt_sum
    · intro K hk
      rcases Nat.eq_zero_or_pos (lowerSum n K) with e|e
      · simp [e]
      exact (hh K (mem_erase.mp hk).1 e).le
    have neg : (-1:F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    exact ⟨-1,mem_erase.mpr ⟨neg,mem_univ _⟩,hh _ neg (bottom_pos hn3)⟩
  have l := marked_loss h2 hn hn3 hq hd hsize hr 1
  have u := lower_prefix h2 n 1
  have z := (lu_pooled_prefix_balance h2 (show 0+1<n by omega)).2
  change prefixPool F n 1 true + prefixPool F n 1 false = lu_pooled_survivor_count F n 0 at z
  omega
