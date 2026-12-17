import AFTD.Prelude
import AFTD.Kb.Tcs.LuTwoRawWindows
import AFTD.Kb.Tcs.LuShortPrimeCost
import AFTD.Kb.Tcs.LuRootHeadCard
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMediumSplitConcentration
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# lu_root_window_capacity

Topic: graphs   Node: cdc20eed0beb

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

Let q≥5 be odd. Assume K and the image of n nonzero, m≤n, 1≤s, r≤m, 100n≤q^(2s), q≤2^L and two distinct reduced roots at a linear prime. A degree-m monic D covers r coefficients if roots of X^(n%2) Y (X^(n/2)−Y)≡K modulo D of degree below m realize every choice of the coefficients of degrees m−r through m−1. If 180s+36sLr+205100(4s+1+r)≤m then one can prescribe the r coefficients below the monic term on D as well and still get a covering D. Conversely, existence of any covering D implies q^(rs)≤2^(m+s q^s). For n=2m+1 at fixed q take the least s with 100n≤q^(2s). Both bounds then have order m/log m for the maximum window length.
-/

set_option maxHeartbeats 2200000
namespace LUWindowBound
open Polynomial Finset Classical LUCount LUPoly LUMark
variable {F : Type} [Field F] [Fintype F] {K : F} {n : ℕ} {D : F[X]}

lemma count (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (s : ℕ) (hd : D.Monic) :
    (solutions n K D).card ^ s ≤
      2 ^ (D.natDegree + s * ((small F s).filter fun u => u ∣ D).card) := by
  induction D using WellFounded.induction (measure (natDegree (R:=F))).wf with
  | h D ih =>
  by_cases unit : IsUnit D
  · rw [hd.eq_one_of_isUnit unit]
    have eq : (solutions n K 1).card = 1 := by
      have h := rho_one n K
      unfold rho at h
      exact_mod_cast h
    rw [eq,one_pow]
    exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨p,pm,pi,E,d⟩ := exists_monic_irreducible_factor D unit
  rw [mul_comm] at d
  have em := pm.of_mul_monic_right (show (E*p).Monic by rwa [←d])
  have deg : D.natDegree = E.natDegree+p.natDegree := by
    rw [d,natDegree_mul em.ne_zero pm.ne_zero]
  have less := pi.natDegree_pos
  have prev := ih E (show E.natDegree < D.natDegree by omega) em
  have mono : ((small F s).filter fun v => v ∣ E).card ≤
      ((small F s).filter fun v => v ∣ E*p).card := by
    apply card_le_card
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨a,dvd_mul_of_dvd_left b _⟩
  rw [d, natDegree_mul em.ne_zero pm.ne_zero]
  by_cases rep : p ∣ E
  · have e : (solutions n K (E*p)).card ≤ (solutions n K E).card := by
      have z := repeat_le h2 hn hk ⟨pm,pi⟩ em rep
      unfold rho at z
      exact_mod_cast z
    refine ((Nat.pow_le_pow_left e _).trans prev).trans ?_
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_left s mono))
  have e : (solutions n K (E*p)).card ≤ 2*(solutions n K E).card := by
    have z := LUMedium.local_le h2 hn hk ⟨pm,pi⟩ em 0
    simp only [rootWeight,pow_zero,one_mul,rho] at z
    exact_mod_cast z
  refine (Nat.pow_le_pow_left e s).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ prev).trans ?_
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases short : p.natDegree < s
  · have u := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (lu_short_prime_cost short rep))
    rw [Nat.mul_succ] at u
    omega
  have u := Nat.mul_le_mul_left s mono
  omega

end LUWindowBound

open Polynomial LUCount LUPoly LUCover in
theorem lu_root_window_capacity {F : Type} [Field F] [Fintype F] {K : F}
    {n m r s L : ℕ} (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) (hk : K ≠ 0)
    (hn : (n:F) ≠ 0) (hm : m ≤ n) (hs : 1 ≤ s) (hr : r ≤ m)
    (scale : 100*n ≤ Nat.card F^(2*s)) (cost : Nat.card F ≤ 2^L)
    (base : (splitPrimes n K 1).Nonempty) :
    let covers := fun D : F[X] =>
      ∀ U ∈ small F m, ∃ Y ∈ solutions n K D, (Y-U).degree < ↑(m-r)
    (180*s+36*s*L*r+205100*(4*s+1+r) ≤ m →
      ∀ M ∈ mons F m, ∃ D ∈ mons F m, (D-M).degree < ↑(m-r) ∧ covers D) ∧
    ((∃ D ∈ mons F m, covers D) → Nat.card F^(r*s) ≤ 2^(m+s*Nat.card F^s)) := by
  classical
  intro covers
  constructor
  · intro size
    let t := 15+3*L*r
    let a := 4*s
    let N := 100*(a+1+r)
    let d := 2050*N
    let j := m-(t*a+d)
    have width : 3*(t*a) + d + N ≤ m := by
      dsimp [t,d,N,a]
      linarith only [size]
    have tl : r ≤ t*a := by
      have pos : 1 ≤ L := by
        by_contra! z
        rw [show L=0 by omega,pow_zero] at cost
        omega
      have v : r ≤ L*r := by simpa using Nat.mul_le_mul_right r pos
      have v' : L*r ≤ t := by unfold t;rw [mul_assoc];omega
      exact v.trans (v'.trans (by simpa using Nat.mul_le_mul_left t (by unfold a;omega : 1 ≤ a)))
    have space : 18432*Nat.card F^(3*r) ≤ 2^t := by
      calc
        _ ≤ 2^15*(2^L)^(3*r) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cost _)
        _ = 2^t := by rw [←pow_mul,←pow_add];unfold t; ring_nf
    exact lu_two_raw_windows (N:=N) (d:=d) (j:=j) h2 hq hk base
      (by unfold a;omega) (by unfold t;omega) tl (by unfold j;omega) le_rfl
      (by unfold j;omega) (by unfold j;omega) le_rfl (by unfold j;omega)
      (by rw [show a/2=2*s by unfold a;omega];exact scale) space
  rintro ⟨D,hD,hit⟩
  obtain ⟨mon,deg⟩ := mem_mons.mp hD
  have nr := lu_root_head_card (K:=K) (n:=n) (D:=D) hr hit
  rw [pow_mul]
  refine ((Nat.pow_le_pow_left nr s).trans (LUWindowBound.count h2 hn hk s mon)).trans ?_
  rw [deg]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [←LUPoly.small_card]
  exact Finset.card_filter_le _ _
