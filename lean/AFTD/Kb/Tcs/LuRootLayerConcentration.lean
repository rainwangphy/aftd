import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.M

/-!
# lu_root_layer_concentration

Topic: graphs   Node: e61daf3f9f82

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

Let F be a finite field of order q≥5 with 2 and n nonzero in F, K a nonzero field element and b,m,d natural. Put R=16d²+11. For d≥2, n²≤q^floor(d/2) and 2R≤m≤n, the sum over s<m of LUPoly.amount n K b s times (m−R)(q−1) is at most (m+7R) times LUPoly.amount n K b m.
-/

namespace LUMass
open Polynomial Finset LUCount LUPoly LUMark Classical
variable {F : Type} [Field F] [Fintype F] {K : F} {n j m s : ℕ}
noncomputable section

def groupMass (n : ℕ) (K : F) (b j m : ℕ) :=
  (j:ℝ) * ∑ p ∈ primes F j, primeMass (rootWeight n K b) p m

lemma pos_group (n b j m : ℕ) (K : F) : 0 ≤ groupMass n K b j m :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => sum_nonneg fun D _ =>
    mul_nonneg (by positivity) (rho_pos ..))

lemma low_group (n b : ℕ) (K : F) (h : m < j) : groupMass n K b j m = 0 := by
  rw [groupMass]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro D hd
  have ne : ¬ p ∣ D := by
    obtain ⟨hm,he⟩ := mem_mons.mp hd
    intro e
    have := natDegree_le_of_dvd e hm.ne_zero
    rw [(mem_primes.mp hp).2.2,he] at this
    omega
  rw [multiplicity_eq_zero.mpr ne,Nat.cast_zero,zero_mul]

lemma total_group (n b m : ℕ) (K : F) :
    (m:ℝ)*(amount n K b m : ℝ) = ∑ s ∈ range m, groupMass n K b (m-s) m := by
  rw [← root_mass_eq,degree_mass]
  symm
  refine sum_bij' (fun s _ => m-s) (fun j _ => m-j) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have := mem_range.mp hs
    exact mem_Icc.mpr (by omega)
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro s hs
    have := mem_range.mp hs
    omega
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro s _
    rfl

lemma upper_group (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (b s : ℕ) (hj : 1 ≤ j) :
    groupMass n K b j (j+s) ≤
      2*(amount n K b s:ℝ) * (Nat.card F:ℝ)^j + groupMass n K b j s := by
  let M := primeMass (rootWeight n K b)
  let A : ℝ := amount n K b s
  have hu (p) (hp : p ∈ primes F j) :
      M p (j+s) ≤ 2*A + M p s := by
    obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
    rw [←hd]
    exact (lu_marked_prime_one_step h2 hn hk ⟨hm,hi⟩ b s).1
  have h := mul_le_mul_of_nonneg_left (sum_le_sum hu) (Nat.cast_nonneg (α:=ℝ) j)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add] at h
  apply h.trans
  apply add_le_add_left
  have le : (j:ℝ)*(primes F j).card ≤ (Nat.card F:ℝ)^j :=
    by exact_mod_cast LUCount.upper F j hj
  have pos : 0 ≤ 2*A := by unfold A;positivity
  change _ ≤ 2*A*_
  linarith only [mul_le_mul_of_nonneg_left le pos]

lemma error_group (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (b s : ℕ) (hj : 2 ≤ j) :
    let q : ℝ := Nat.card F
    let A : ℝ := amount n K b s
    |groupMass n K b j (j+s) - q^j*A| ≤
      ((2*j+3*n:ℝ)/q^(j/2))*q^j*A + 2*groupMass n K b j s := by
  intro q A
  let M := primeMass (rootWeight n K b)
  have hu (p) (hp : p ∈ primes F j) :
      |M p (j+s) - rho n K p*A| ≤ 2*M p s := by
    obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
    have nx : p ≠ X := fun e => by rw [e,natDegree_X] at hd;omega
    have h := (lu_marked_prime_one_step h2 hn hk ⟨hm,hi⟩ b s).2
    rw [hd,if_neg nx,add_zero] at h
    exact h
  let R := (j:ℝ)*(∑ p ∈ primes F j, rho n K p)
  have e : |groupMass n K b j (j+s) - R*A| ≤ 2*groupMass n K b j s := by
    have h := mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum hu))
      (Nat.cast_nonneg (α:=ℝ) j)
    rw [sum_sub_distrib,←sum_mul,←mul_sum,←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      ←abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),mul_sub,←mul_assoc,mul_left_comm (j:ℝ) 2] at h
    exact h
  have q1 : 1 ≤ q := by unfold q; linarith [q2 F]
  have p0 : 0 < q^(j/2) := by positivity
  have z : q^(j/2) ≤ q^j / q^(j/2) := by
    rw [le_div_iff₀ p0,←pow_add]
    exact pow_le_pow_right₀ q1 (by omega)
  have e' : |R-q^j| ≤ ((2*j+3*n:ℝ)/q^(j/2))*q^j := by
    apply (lu_degree_prime_root_estimate h2 hk (by
      by_contra! u;have : n=0 := by omega
      simp [this] at hn) hj).trans
    change (2*j:ℝ)*q^(j/2)+3*n/q^(j/2)*q^j ≤ _
    rw [add_div,add_mul]
    have h := mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(j:ℝ) by positivity)
    rw [←mul_div_assoc,←div_mul_eq_mul_div] at h
    exact add_le_add_left h _
  have ha : 0 ≤ A := by unfold A;positivity
  have h : |R*A-q^j*A| ≤ ((2*j+3*n:ℝ)/q^(j/2))*q^j*A := by
    rw [←sub_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right e' ha
  rw [add_comm _ (2*groupMass ..)]
  exact (abs_sub_le _ _ _).trans (add_le_add e h)

lemma from_roots (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hq : 5 ≤ Nat.card F) (b : ℕ) :
    let q : ℝ := Nat.card F
    Data q n (fun m => (amount n K b m:ℝ)/q^m) (fun j m => groupMass n K b j m/q^m) := by
  intro q
  have q5 : 5 ≤ q := by unfold q;exact_mod_cast hq
  have q0 : 0 < q := by linarith
  refine ⟨q5,fun _ => by positivity,
    fun j m => div_nonneg (pos_group ..) (by positivity),?_,?_,?_,?_⟩
  · intro j m l
    rw [low_group n b K l,zero_div]
  · intro m
    rw [←mul_div_assoc,total_group,←sum_div]
  · intro j s hj
    have h := upper_group h2 hn hk b s hj
    change groupMass n K b j (j+s) ≤ 2*(amount n K b s:ℝ)*q^j + _ at h
    rw [pow_add]
    apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ q^j*q^s)).trans
    exact le_of_eq (by field_simp)
  · intro j s hj
    have h :
        |groupMass n K b j (j+s) - q^j*(amount n K b s:ℝ)| ≤
        ((2*j+3*n:ℝ)/q^(j/2))*q^j*(amount n K b s:ℝ) + 2*groupMass n K b j s :=
      error_group h2 hn hk b s hj
    rw [pow_add,show (amount n K b s:ℝ)/q^s = q^j*(amount n K b s:ℝ)/(q^j*q^s)
      by field_simp,←sub_div,abs_div,abs_of_pos (by positivity : 0 < q^j*q^s)]
    apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ q^j*q^s)).trans
    exact le_of_eq (by field_simp)
end
end LUMass

open Finset LUMass LUPoly in
theorem lu_root_layer_concentration {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) {n m d : ℕ} (hn : (n:F) ≠ 0) {K : F} (hk : K ≠ 0) (b : ℕ)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 2*radius d ≤ m) (mn : m ≤ n) :
    (m-radius d)*((Nat.card F:ℝ)-1)*(∑ s ∈ range m, (amount n K b s:ℝ)) ≤
      (m+7*radius d)*(amount n K b m:ℝ) := by
  have h := lu_layer_concentration_of_data (from_roots h2 hn hk hq b) hd hsize hr mn
  have z : 0 < (Nat.card F:ℝ) := card_posR F
  have e (s : ℕ) : (Nat.card F:ℝ)^s*((amount n K b s:ℝ)/(Nat.card F:ℝ)^s) = amount n K b s := by
    field_simp
  simpa only [e] using h
