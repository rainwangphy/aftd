import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeDivisorMean

/-!
# lu_marked_prime_one_step

Topic: graphs   Node: 79c62f003e7b

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. Prime factor counts for the pooled prefix comparison, following lu_layer_growth and the polynomial sieve in lu_edge_divisor_mean.

Suppose 2 and n are nonzero in the finite field, and K is nonzero. Weight each monic D by the number of roots in LUPoly.solutions n K (X^b D), and write M(s) for the mass in degree s counted with multiplicity of the monic prime p, A for the unmarked mass at r. At degree r+deg p one has M≤2A+M(r) and the absolute deviation of M from rho(n,K,p) times A is at most 2M(r) plus a further 2A only when p=X.
-/

namespace LUMark
open Polynomial LUCount LUPoly Finset Classical
variable {F : Type} [Field F] [Fintype F] {p E D A : F[X]} {n r : ℕ} {K : F}
noncomputable section

def rootWeight (n : ℕ) (K : F) (b : ℕ) (E : F[X]) := rho n K (X^b * E)

lemma repeat_le (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (ha : A.Monic) (hd : p ∣ A) :
    rho n K (A*p) ≤ rho n K A := by
  have hs := (ha.mul hp.1).ne_zero
  rw [rho,rho,Nat.cast_le]
  apply card_le_card_of_injOn (fun P => P%A)
  · intro P hP
    have hu := ((mem_sol hs).mp hP).2
    exact (mem_sol ha.ne_zero).mpr ⟨EuclideanDomain.mod_lt _ ha.ne_zero,
      H_dvd ((dvd_mul_right ..).trans hu) (dvd_sub_comm.mp (LUPoly.rem P A))⟩
  intro P hP Q hQ he
  by_contra ne
  obtain ⟨h1,h2'⟩ := (mem_sol hs).mp hP
  obtain ⟨h3,h4⟩ := (mem_sol hs).mp hQ
  exact (hp.2.coprime_iff_not_dvd.mp (two_residues h2 hn hk (.inr hp)
    ha.ne_zero h2' h4 h1 h3 (rem_same he) ne).1) hd

lemma local_bounds (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (he : E.Monic) (b : ℕ) :
    let W := rootWeight n K b
    let l : ℝ := multiplicity p E
    (l+1) * W (E*p) ≤ 2 * W E + l * W E ∧
    |(l+1) * W (E*p) - rho n K p * W E| ≤
      2 * (l * W E) + (if p=X then 2 * W E else 0) := by
  have eq : rootWeight n K b (E*p) = rho n K (X^b*E*p) := by rw [rootWeight,mul_assoc]
  have ha := (monic_X_pow (R:=F) b).mul he
  have v : 0 ≤ rootWeight n K b E := rho_pos ..
  have u : 0 ≤ rootWeight n K b (E*p) := rho_pos ..
  have l : 0 ≤ (multiplicity p E : ℝ) := by positivity
  have rp : rho n K p ≤ 2 := by
    have h := (abs_le.mp (linear_le hk n hp)).2
    unfold LUPoly.linear at h
    linarith
  have t : rho n K p * rootWeight n K b E ≤ 2*rootWeight n K b E := mul_le_mul_of_nonneg_right rp v
  have t0 : 0 ≤ rho n K p * rootWeight n K b E := mul_nonneg (rho_pos ..) v
  dsimp only
  by_cases hd : p ∣ X^b*E
  · have z : rootWeight n K b (E*p) ≤ rootWeight n K b E := eq.trans_le (repeat_le h2 hn hk hp ha hd)
    have z' := mul_le_mul_of_nonneg_left z (add_nonneg l zero_le_one)
    have zu : 0 ≤ ((multiplicity p E:ℝ)+1) * rootWeight n K b (E*p) :=
      mul_nonneg (add_nonneg l zero_le_one) u
    refine ⟨by linarith only [z',v],?_⟩
    rw [abs_le]
    split
    next =>
      have := mul_nonneg l v
      constructor <;> linarith
    next nx =>
      have hE := (hp.2.prime.dvd_mul.mp hd).resolve_left (fun h =>
        sep hp ⟨monic_X,irreducible_X⟩ nx (hp.2.prime.dvd_of_dvd_pow h))
      have le : (1:ℝ) ≤ multiplicity p E := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt multiplicity_eq_zero.mp (not_not.mpr hE))
      have := mul_le_mul_of_nonneg_right le v
      constructor <;> linarith
  · have ne : ¬ p ∣ E := fun h => hd (dvd_mul_of_dvd_right h _)
    have a : rootWeight n K b (E*p) = rho n K p * rootWeight n K b E := by
      rw [eq,rho_mul _ _ _ _ ha hp.1 (hp.2.coprime_iff_not_dvd.mpr hd).symm,mul_comm]
      rfl
    rw [multiplicity_eq_zero.mpr ne,Nat.cast_zero,zero_add,one_mul,zero_mul,add_zero,a,
      sub_self,abs_zero,mul_zero,zero_add]
    exact ⟨t,by split <;> linarith⟩

lemma root_mass_eq (n b r : ℕ) (K : F) :
    monicMass (rootWeight n K b) r = amount n K b r := by
  rw [amount,Nat.cast_sum]
  rfl
end
end LUMark

open Polynomial Finset LUCount LUPoly LUMark Classical in
theorem lu_marked_prime_one_step {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) {n : ℕ} (hn : (n:F) ≠ 0) {K : F} (hk : K ≠ 0)
    {p : F[X]} (hp : p.Monic ∧ Irreducible p) (b r : ℕ) :
    let M := primeMass (rootWeight n K b) p
    let A : ℝ := amount n K b r
    M (p.natDegree+r) ≤ 2*A+M r ∧
    |M (p.natDegree+r)-rho n K p*A| ≤ 2*M r + (if p=X then 2*A else 0) := by
  classical
  dsimp only
  rw [←root_mass_eq,mark_step _ hp,monicMass,primeMass,mul_sum,←sum_add_distrib]
  constructor
  · exact sum_le_sum (fun E he => (local_bounds h2 hn hk hp (mem_mons.mp he).1 b).1)
  simp only [mul_sum]
  rw [←sum_sub_distrib]
  have eq : (if p=X then ∑ D ∈ mons F r, 2*rootWeight n K b D else 0) =
      ∑ D ∈ mons F r, if p=X then 2*rootWeight n K b D else 0 := by split <;> simp_all
  rw [eq,←sum_add_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun E he => (local_bounds h2 hn hk hp (mem_mons.mp he).1 b).2)
