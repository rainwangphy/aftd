import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerSplitDiscrepancy
import AFTD.Kb.Tcs.LuMediumSplitConcentration
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMeanRecursion

/-!
# lu_split_block_obstruction

Topic: graphs   Node: 1a306a7966ca

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Limit on the relative error method of lu_logarithmic_split_law for the quadratic congruences in the half-word criterion. The paper proves the characteristic-two case and gives no such estimate in odd characteristic. Compare the CRT equidistribution setting of arXiv:2003.12965.

Let F be a finite field of odd order q≥5, n a natural number nonzero in F, K a nonzero element of F, and d,m natural numbers satisfying 2≤d, n²≤q^floor(d/2), m≤n, and 2(16d²+11)≤m. Let b be any natural number and W(D)=LUMark.rootWeight n K b D. Let g take polynomials over F into any type β, and suppose each fibre on monic polynomials of degree m contains at most u elements. Assign any nonnegative integer N(y) to each label y. If α≥0 is real and 4αu m(m+1)(m+2)(m+3)(m+4)≤1, then the sum, over labels attained on that layer, of |N(y)−α times the sum of W(D) over that fibre in the layer| is at least α/2 times LUPoly.amount n K b m.
-/

namespace LUBlock
open Polynomial Finset LUCount LUPoly LUMark LUMass Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d b j m s : ℕ} {p : F[X]} {K : F}

def rising (m : ℕ) := ((m:ℝ)+1)*(m+2)*(m+3)*(m+4)

lemma rising_pos (m : ℕ) : 0 ≤ rising m := by unfold rising; positivity

lemma rising_mono {s m : ℕ} (h : s ≤ m) : rising s ≤ rising m := by
  have t : (s:ℝ) ≤ m := by exact_mod_cast h
  unfold rising
  gcongr

lemma rising_sum (m : ℕ) : ∑ s ∈ range m, 5*rising s = (m:ℝ)*rising m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    unfold rising
    push_cast
    ring

lemma step (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (b s : ℕ) :
    let H := fun D => (rootWeight n K b D)^2
    primeMass H p (p.natDegree+s) ≤ 4 * monicMass H s + primeMass H p s := by
  intro H
  rw [mark_step H hp,monicMass,primeMass,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun E hE => ?_
  have he := (mem_mons.mp hE).1
  have v : 0 ≤ rootWeight n K b (E*p) := rho_pos ..
  have a : H (E*p) ≤ 4 * H E := by
    have u := pow_le_pow_left₀ v (LUMedium.local_le h2 hn hk hp he b) 2
    unfold H
    linarith only [u]
  rw [add_mul,one_mul,add_comm (_ * H (E*p))]
  refine add_le_add a ?_
  by_cases hd : p ∣ E
  · have u : rootWeight n K b (E*p) ≤ rootWeight n K b E := by
      unfold rootWeight
      rw [←mul_assoc]
      exact repeat_le h2 hn hk hp ((monic_X_pow b).mul he) (dvd_mul_of_dvd_right hd _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v u _) (Nat.cast_nonneg _)
  · rw [multiplicity_eq_zero.mpr hd,Nat.cast_zero,zero_mul,zero_mul]

lemma prime_upper (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hq : 5 ≤ Nat.card F) (hp : p ∈ primes F j) (hj : 1 ≤ j)
    (b : ℕ) (B : ℝ) (hb : 0 ≤ B) (s : ℕ)
    (ha : ∀ t ≤ s, monicMass (fun D => (rootWeight n K b D)^2) t ≤ B*(Nat.card F:ℝ)^t) :
    primeMass (fun D => (rootWeight n K b D)^2) p (j+s) ≤ 5*B*(Nat.card F:ℝ)^s := by
  let H := fun D => (rootWeight n K b D)^2
  let q : ℝ := Nat.card F
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  have q5 : 5 ≤ q := by unfold q; exact_mod_cast hq
  have q0 : 0 < q := by linarith
  induction s using Nat.strong_induction_on with
  | h s ih =>
  have prev : primeMass H p s ≤ B*q^s := by
    by_cases hs : s < j
    · have e : primeMass H p s = 0 := by
        refine sum_eq_zero fun D hD => ?_
        obtain ⟨hm',hd'⟩ := mem_mons.mp hD
        have nd : ¬ p ∣ D := by
          intro u
          have := natDegree_le_of_dvd u hm'.ne_zero
          omega
        rw [multiplicity_eq_zero.mpr nd,Nat.cast_zero,zero_mul]
      rw [e]
      positivity
    let t := s-j
    have ht : j+t=s := by unfold t; omega
    have z := ih t (by omega) (fun l hl => ha l (by omega))
    rw [ht] at z
    apply z.trans
    change 5*B*q^t ≤ _
    conv_rhs => rw [←ht,pow_add]
    have f : 5 ≤ q^j := q5.trans (le_self_pow₀ (by linarith) (by omega))
    rw [mul_comm 5,mul_assoc]
    gcongr
  have u := step h2 hn hk ⟨hm,hi⟩ b s
  rw [hd] at u
  apply u.trans
  change 4 * monicMass H s + _ ≤ 5*B*q^s
  have v : monicMass H s ≤ B*q^s := ha s le_rfl
  linarith only [prev,v]

lemma square (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hq : 5 ≤ Nat.card F) (b m : ℕ) :
    monicMass (fun D => (rootWeight n K b D)^2) m ≤
      (amount n K b 0:ℝ)*rising m*(Nat.card F:ℝ)^m := by
  let H := fun D => (rootWeight n K b D)^2
  let q : ℝ := Nat.card F
  let A : ℝ := amount n K b 0
  have A0 : 0 ≤ A := by unfold A; positivity
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  induction m using Nat.strong_induction_on with
  | h m ih =>
  by_cases hm : m=0
  · subst m
    have hs : mons F 0 = {1} := by
      ext D
      rw [mem_singleton,mem_mons]
      exact ⟨fun hh => hh.1.natDegree_eq_zero.mp hh.2,
        by rintro rfl; exact ⟨monic_one,natDegree_one⟩⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => hn (by rw [e,Nat.cast_zero]))
    have u := allX h2 hn' hk b
    rw [←root_mass_eq,monicMass,monicMass,hs,sum_singleton,sum_singleton,rootWeight,mul_one]
    norm_num [rising]
    nlinarith [rho_pos n K ((X:F[X])^b)]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  rw [degree_mass]
  have part : (∑ j ∈ Icc 1 m, (j:ℝ)*∑ p ∈ primes F j, primeMass H p m) =
      ∑ s ∈ range m, ((m-s:ℕ):ℝ)*∑ p ∈ primes F (m-s), primeMass H p m := by
    symm
    refine sum_bij' (fun s _ => m-s) (fun j _ => m-j) ?_ ?_ ?_ ?_ ?_
    · intro s hs; have := mem_range.mp hs; exact mem_Icc.mpr (by omega)
    · intro j hj; have := mem_Icc.mp hj; exact mem_range.mpr (by omega)
    · intro s hs; have := mem_range.mp hs; omega
    · intro j hj; have := mem_Icc.mp hj; omega
    · intro s _; rfl
  rw [part]
  calc
    _ ≤ ∑ s ∈ range m, 5*rising s*(A*q^m) := by
      refine sum_le_sum fun s hs => ?_
      have sm := mem_range.mp hs
      let j := m-s
      have hj : 1 ≤ j := by unfold j; omega
      have js : j+s=m := by unfold j; omega
      have hnB := mul_nonneg A0 (rising_pos s)
      have u (p) (hp : p ∈ primes F j) : primeMass H p m ≤ 5*(A*rising s)*q^s := by
        have a := prime_upper h2 hn hk hq hp hj b (A*rising s) hnB s
          (fun t ht => (ih t (by omega)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rising_mono ht) A0)
              (pow_nonneg q0 _)))
        rw [js] at a
        exact a
      have t := mul_le_mul_of_nonneg_left (sum_le_sum u) (Nat.cast_nonneg (α:=ℝ) j)
      rw [sum_const,nsmul_eq_mul,←mul_assoc] at t
      have f : (j:ℝ)*(primes F j).card ≤ q^j := by unfold q; exact_mod_cast LUCount.upper F j hj
      apply t.trans
      apply (mul_le_mul_of_nonneg_right f (show 0 ≤ 5*(A*rising s)*q^s by positivity)).trans
      rw [←js,pow_add]
      exact le_of_eq (by ring)
    _ = _ := by rw [←sum_mul,rising_sum]; unfold A q; ring

lemma relative (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d) (hp : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (hr : 2*radius d ≤ m) (b : ℕ) :
    monicMass (fun D => (rootWeight n K b D)^2) m ≤
      2*m*rising m*(amount n K b m:ℝ) := by
  have H := from_roots h2 hn hk hq b
  have mm : 0 < m := by
    have u : 0 < (m:ℝ) := by linarith [(radii d).1]
    exact_mod_cast u
  have h := (H.at_le mm).trans (LUCentral.acc_bound H hd hp mn hr)
  rw [pow_zero,div_one,←mul_div_assoc] at h
  have q5 : 5 ≤ (Nat.card F:ℝ) := by exact_mod_cast hq
  have z := (le_div_iff₀ (show 0 < (Nat.card F:ℝ)^m by positivity)).mp h
  exact (square h2 hn hk hq b m).trans (by
    linarith only [mul_le_mul_of_nonneg_right z (rising_pos m)])

lemma rounding (x : ℝ) (k : ℕ) : x - x^2 ≤ |(k:ℝ) - x| := by
  by_cases h : k = 0
  · subst k
    rw [Nat.cast_zero,zero_sub,abs_neg]
    linarith only [le_abs_self x,sq_nonneg x]
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  nlinarith only [h1,le_abs_self ((k:ℝ)-x),sq_nonneg (x-1)]

lemma blocks {ι β : Type} (S : Finset ι) (g : ι → β) (W : ι → ℝ) (N : β → ℕ)
    (α : ℝ) (u : ℕ) (hu : ∀ y ∈ S.image g, (S.filter fun D => g D = y).card ≤ u) :
    α*(∑ D ∈ S, W D) - α^2*u*(∑ D ∈ S, W D^2) ≤
      ∑ y ∈ S.image g, |(N y:ℝ) - α*(∑ D ∈ S with g D = y, W D)| := by
  have h : ∀ x ∈ S, g x ∈ S.image g := fun _ hx => mem_image_of_mem _ hx
  rw [←sum_fiberwise_of_maps_to h W,←sum_fiberwise_of_maps_to h (fun D => W D^2),
    mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun y hy => le_trans ?_ (rounding _ _)
  refine sub_le_sub_left ?_ _
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg α)
  exact (sq_sum_le_card_mul_sum_sq (s:=S.filter fun D => g D = y) (f:=W)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu y hy) (sum_nonneg fun _ _ => sq_nonneg _))

end
end LUBlock

open Polynomial Finset LUCount LUPoly LUMark LUMass Classical in
theorem lu_split_block_obstruction {F β : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) {n m d : ℕ} (hn : (n:F) ≠ 0)
    {K : F} (hk : K ≠ 0) (hd : 2 ≤ d) (hp : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (hr : 2*radius d ≤ m) (b : ℕ)
    (g : F[X] → β) (N : β → ℕ) (u : ℕ)
    (hu : ∀ y ∈ (mons F m).image g, ((mons F m).filter fun D => g D = y).card ≤ u)
    (α : ℝ) (hα : 0 ≤ α) (h : 4*α*u*m*((m:ℝ)+1)*(m+2)*(m+3)*(m+4) ≤ 1) :
    α/2*(amount n K b m:ℝ) ≤ ∑ y ∈ (mons F m).image g,
      |(N y:ℝ) - α*(∑ D ∈ mons F m with g D = y, rootWeight n K b D)| := by
  have u1 := LUBlock.blocks (mons F m) g (rootWeight n K b) N α u hu
  have z := LUBlock.relative h2 hn hk hq hd hp mn hr b
  rw [show (∑ D ∈ mons F m, rootWeight n K b D) = (amount n K b m:ℝ) from root_mass_eq ..] at u1
  apply le_trans _ u1
  have l := mul_le_mul_of_nonneg_left z (show 0 ≤ α^2*u by positivity)
  have v := mul_le_mul_of_nonneg_right h (show 0 ≤ α*(amount n K b m:ℝ) by positivity)
  unfold monicMass LUBlock.rising at l
  linarith only [l,v]
