import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuDataLargeFactorDensity
import AFTD.Kb.Tcs.LuLargePrimeMass
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.G

/-!
# lu_shift_large_prime_density

Topic: graphs   Node: ac160c94c80c

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

For a field of order q≥5 with 2 and n nonzero, K nonzero and b natural, put R=16d²+11. If d≥2, n²≤q^floor(d/2) and 128R≤m≤n, at least three fifths of LUPoly.amount n K b m is carried by monic D with an irreducible factor of degree strictly above m/2, as counted by LUMass.marked.
-/

namespace LUMass
open Polynomial Finset LUCount LUPoly LUMark Classical
variable {F : Type} [Field F] [Fintype F] {K : F} {n d m : ℕ}
noncomputable section

def marked (G : F[X] → ℝ) (m : ℕ) :=
  ∑ p ∈ bigPrimes F m, ∑ E ∈ mons F (m-p.natDegree), G (E*p)

lemma group_high (G : F[X] → ℝ) (m : ℕ) :
    marked G m = ∑ s ∈ range ((m+1)/2), ∑ p ∈ primes F (m-s), primeMass G p m := by
  have ht (p : F[X]) (hp : p ∈ bigPrimes F m) : m-p.natDegree ∈ range ((m+1)/2) := by
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have := (mem_allP.mp a).2
    exact mem_range.mpr (by omega)
  rw [marked,←sum_fiberwise_of_maps_to (g:=fun p : F[X] => m-p.natDegree) ht]
  apply sum_congr rfl
  intro s hs
  have sl := mem_range.mp hs
  have eq : (bigPrimes F m).filter (fun p => m-p.natDegree=s)=primes F (m-s) := by
    ext p
    simp only [bigPrimes,mem_filter,mem_allP,mem_primes]
    constructor
    · rintro ⟨⟨⟨⟨hm,hi⟩,l⟩,b⟩,e⟩
      exact ⟨hm,hi,by omega⟩
    · rintro ⟨hm,hi,e⟩
      exact ⟨⟨⟨⟨hm,hi⟩,by omega⟩,by omega⟩,by omega⟩
  rw [eq]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h,i,l⟩ := mem_primes.mp hp
  have e := mark_step G (p:=p) ⟨h,i⟩ (m-p.natDegree)
  rw [Nat.add_sub_of_le (by omega : p.natDegree ≤ m)] at e
  rw [e]
  apply sum_congr rfl
  intro E he
  obtain ⟨hm,hd⟩ := mem_mons.mp he
  have ne : ¬ p ∣ E := fun h => by have := natDegree_le_of_dvd h hm.ne_zero; omega
  rw [multiplicity_eq_zero.mpr ne,Nat.cast_zero,zero_add,one_mul]

end
end LUMass

open Polynomial Finset LUCount LUPoly LUMark LUMass in
theorem lu_shift_large_prime_density {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) {n m d : ℕ} (hn : (n:F) ≠ 0) {K : F} (hk : K ≠ 0) (b : ℕ)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2)) (hr : 128*radius d ≤ m) (mn : m ≤ n) :
    3*(amount n K b m:ℝ) ≤ 5*marked (rootWeight n K b) m := by
  let q : ℝ := Nat.card F
  have q0 : 0 < q := card_posR F
  let w := fun s => (∑ p ∈ primes F (m-s), primeMass (rootWeight n K b) p m)/q^m
  have hw (s) (_ : s < (m+1)/2) : 0 ≤ w s :=
    div_nonneg (sum_nonneg fun p _ => sum_nonneg fun D _ =>
      mul_nonneg (by positivity) (rho_pos ..)) (by positivity)
  have he (s) (_ : s < (m+1)/2) :
      ((m-s:ℕ):ℝ)*w s = groupMass n K b (m-s) m/q^m := by rw [groupMass,mul_div_assoc]
  have h := lu_data_large_factor_density (from_roots h2 hn hk hq b) hd hsize hr mn w hw he
  change 3*((amount n K b m:ℝ)/q^m) ≤ _ at h
  unfold w at h
  rw [←sum_div,←group_high,←mul_div_assoc,←mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < q^m)).mp h
