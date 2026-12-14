import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuSieveFibreBound

/-!
# lu_split_prime_supply

Topic: graphs   Node: 35ee80c5d693

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Forcing an initial string of successful splits over small fixed fields. See experiment 61088.

For q the order of a finite field of odd characteristic, nonzero K, 2≤j≤n and q^floor(j/2)≥100n, at least q^j/(4j) monic primes of degree j have two distinct roots of H n K modulo them.
-/

namespace LUCover
open Polynomial LUCount LUPoly Finset Classical
variable {F : Type} [Field F] [Finite F] {P : F[X]} {n j : ℕ} {K : F}
noncomputable section

def splitPrimes (n : ℕ) (K : F) (j : ℕ) :=
  (primes F j).filter fun p => 2 ≤ (solutions n K p).card

lemma only_one (hP : P ≠ 0) (hp : (solutions n K P).card=1) :
    P ∣ X^n-C (4*K) := by
  obtain ⟨Y,hY⟩ := card_eq_one.mp hp
  have mem : Y ∈ solutions n K P := hY.symm ▸ mem_singleton_self _
  have sol := ((mem_sol hP).mp mem).2
  let T := X^(n/2)-Y
  have hv : P ∣ H n K T := by
    have e : H n K T = H n K Y := by unfold H T;ring
    rwa [e]
  have h : T%P ∈ solutions n K P := (mem_sol hP).mpr
    ⟨degree_mod_lt _ hP,H_dvd hv (dvd_sub_comm.mp (LUPoly.rem T P))⟩
  rw [hY,mem_singleton] at h
  exact discr sol (show P ∣ T-Y by rw [←h];exact LUPoly.rem ..)

lemma count_singles (hn : 0 < n) (K : F) (j : ℕ) :
    ((primes F j).filter fun p => (solutions n K p).card=1).card ≤ n := by
  have hd : (X^n-C (4*K)).natDegree=n := natDegree_X_pow_sub_C ..
  have hz : X^n-C (4*K) ≠ 0 := by intro e;rw [e,natDegree_zero] at hd;omega
  refine le_trans (factors _ ?_ hz ?_) hd.le
  · intro p hp
    obtain ⟨a,b,_⟩ := mem_primes.mp (mem_filter.mp hp).1
    exact ⟨a,b⟩
  intro p hp
  obtain ⟨l,h⟩ := mem_filter.mp hp
  exact only_one (mem_primes.mp l).1.ne_zero h

lemma upper_roots (hk : K ≠ 0) (hn : 0 < n) (j : ℕ) :
    ∑ p ∈ primes F j, rho n K p ≤ 2*((splitPrimes n K j).card:ℝ)+n := by
  have u (p) (hp : p ∈ primes F j) :
      rho n K p ≤ (if 2 ≤ (solutions n K p).card then (2:ℝ) else 0) +
       (if (solutions n K p).card=1 then (1:ℝ) else 0) := by
    obtain ⟨a,b,_⟩ := mem_primes.mp hp
    have h := (abs_le.mp (linear_le hk n (p:=p) ⟨a,b⟩)).2
    unfold LUPoly.linear at h
    by_cases hl : 2 ≤ (solutions n K p).card
    · rw [if_pos hl,if_neg (by omega : (solutions n K p).card ≠ 1)]
      linarith
    rcases (show (solutions n K p).card=0 ∨ (solutions n K p).card=1 by omega) with e|e <;>
      norm_num [rho,e]
  apply (sum_le_sum u).trans
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_comm _ (2:ℝ)]
  exact add_le_add_right (by exact_mod_cast count_singles hn K j) _

lemma error_small {q x y : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (hy : 0 < y)
    (h : 100*x ≤ y) (m : y^2 ≤ q) :
    2*x*y+3*x/y*q+x*x ≤ q/2 := by
  have u : 3*x/y ≤ 3/100 := (div_le_iff₀ hy).mpr (by linarith)
  have v : 100*x*y ≤ y*y := mul_le_mul_of_nonneg_right h hy.le
  have t : 100*x*x ≤ y*x := mul_le_mul_of_nonneg_right h hx.le
  linarith only [hq,m,v,t,mul_le_mul_of_nonneg_right u (by linarith : 0 ≤ q)]
end
end LUCover

open Finset Polynomial LUCount LUPoly LUCover in
theorem lu_split_prime_supply {F : Type} [Field F] [Finite F] {K : F} {n j : ℕ}
    (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hj : 2 ≤ j) (hn : j ≤ n)
    (hs : 100*n ≤ Nat.card F^(j/2)) :
    Nat.card F ^ j ≤ 4*j*(splitPrimes n K j).card := by
  let q : ℝ := Nat.card F
  let M := q^(j/2)
  have x : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have q1 : 1 ≤ q := by unfold q;linarith [q2 F]
  have u := error_small (one_le_pow₀ q1 (n:=j)) x (show 0 < M by unfold M;positivity)
    (by unfold M q;exact_mod_cast hs) (by unfold M;rw [←pow_mul];exact pow_le_pow_right₀ q1 (by omega))
  have h := (abs_le.mp (lu_degree_prime_root_estimate h2 hk (show 0<n by omega) hj)).1
  have e := mul_le_mul_of_nonneg_left (upper_roots hk (show 0<n by omega) j) (Nat.cast_nonneg (α:=ℝ) j)
  have t : (j:ℝ) ≤ n := by exact_mod_cast hn
  have v : q^j ≤ 4*(j:ℝ)*(splitPrimes n K j).card := by
    have w := mul_le_mul_of_nonneg_right t (show 0 ≤ M by unfold M;positivity)
    have y := mul_le_mul_of_nonneg_right t x.le
    unfold M q at *
    linarith only [u,h,e,w,y]
  unfold q at v
  exact_mod_cast v
