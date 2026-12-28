import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleCharge

/-!
# anti_ramsey_partition_cycle_end

Topic: combinatorics   Node: 23e6903105a3

Provenance: helper lemma. For OP-4114, arXiv:2612.30376, Question 6.1. Uses the representative and collision ideas of Sections 2 and 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Replace the two end segments by a matching on a cycle and use one balanced factorial inequality.

Let k be the floor half of r and B the size of a k-star. Weight the k-sets by one and each smaller set by the size of its layer divided by the size of layer k−1. If the entire indexed family has T ≤ B top sets, a subfamily whose weighted collision cost times rB is at most B−T has at most B members.
-/

namespace ARNum
open Nat

lemma inc3 {n p : ℕ} (h : n+3 ≤ p) :
    factorial (n+3) ≤ factorial n * p^3 := by
  rw [factorial_succ (n+2), factorial_succ (n+1), factorial_succ n]
  calc
    _ ≤ p * (p * (p * factorial n)) := Nat.mul_le_mul h
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by ring

lemma inc4 (n : ℕ) :
    factorial n * (n+1)^4 ≤ factorial (n+4) := by
  rw [factorial_succ (n+3), factorial_succ (n+2), factorial_succ (n+1), factorial_succ n]
  calc
    _ = (n+1) * ((n+1) * ((n+1) * ((n+1) * factorial n))) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl))

lemma absorb {u v p q : ℕ} (h : 6*v ≤ 7*u) (e : 16*p ≤ 15*q) :
    v * p^3 ≤ u * q^3 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*16^3 by decide)
  calc
    _ = 6*v * (16*p)^3 := by ring
    _ ≤ 7*u * (15*q)^3 := Nat.mul_le_mul h (Nat.pow_le_pow_left e 3)
    _ = (7*15^3) * (u*q^3) := by ring
    _ ≤ (6*16^3) * (u*q^3) := Nat.mul_le_mul_right _ (by decide)

/-- In six steps the two factorials on the left each gain three factors.
The factorial on the right gains four. -/
lemma growth {r k a b c a' b' c' p q q' d : ℕ}
    (ih : 28*r^3*k*(a*b)^2 ≤ c^3*q^d)
    (ha : a' ≤ a*p^3) (hb : b' ≤ b*p^3) (hc : c*q^4 ≤ c')
    (hr : 6*(r+6) ≤ 7*r) (hk : 6*(k+3) ≤ 7*k)
    (e : 16*p ≤ 15*q) (hq : q ≤ q') :
    28*(r+6)^3*(k+3)*(a'*b')^2 ≤ c'^3*q'^d := by
  calc
    _ ≤ 28*(r+6)^3*(k+3)*((a*p^3)*(b*p^3))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 2)
    _ = 28*((r+6)*p^3)^3*((k+3)*p^3)*(a*b)^2 := by ring
    _ ≤ 28*(r*q^3)^3*(k*q^3)*(a*b)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (absorb hr e) 3)) (absorb hk e))
    _ = 28*r^3*k*(a*b)^2 * q^12 := by ring
    _ ≤ c^3*q^d * q^12 := Nat.mul_le_mul_right _ ih
    _ = (c*q^4)^3 * q^d := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hc 3) (Nat.pow_le_pow_left hq d)

end ARNum

open Nat in
theorem anti_ramsey_partition_factorial_gap (r : ℕ) (hr : 36 ≤ r) :
    28*r^3*(r/2)*(factorial (r/2-1)*factorial (r-r/2+1))^2 ≤
      (factorial (2*r/3))^3 * (2*r/3+1)^(2*r%3) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases small : r < 42
    · interval_cases r <;> decide +kernel
    obtain ⟨n,rfl⟩ : ∃ n, r = n+6 := ⟨r-6,by omega⟩
    rw [show (n+6)/2-1 = n/2-1+3 by omega,
        show n+6-(n+6)/2+1 = n-n/2+1+3 by omega,
        show (n+6)/2 = n/2+3 by omega,
        show 2*(n+6)/3 = 2*n/3+4 by omega,
        show 2*(n+6)%3 = 2*n%3 by omega]
    exact ARNum.growth (p := n-n/2+4) (ih n (by omega) (by omega))
      (ARNum.inc3 (by omega)) (ARNum.inc3 (by omega)) (ARNum.inc4 _)
      (by omega) (by omega) (by omega) (by omega)

namespace ARFactor
open Nat

lemma below (q t n : ℕ) (h : t ≤ n) (hn : n ≤ q) :
    factorial n * (q+1)^t ≤ factorial t * (q+1)^n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    rw [factorial_succ,pow_succ (q+1) n]
    calc
      _ = (n+1) * (factorial n * (q+1)^t) := by ac_rfl
      _ ≤ (q+1) * (factorial t * (q+1)^n) :=
        Nat.mul_le_mul (by omega) (ih (by omega))
      _ = _ := by ac_rfl

/-- At index q the consecutive factorial ratios cross q+1. -/
lemma support (q t : ℕ) :
    factorial q * (q+1)^t ≤ factorial t * (q+1)^q := by
  rcases le_total t q with h|h
  · exact below q t q h le_rfl
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih =>
    rw [factorial_succ,pow_succ (q+1) t]
    calc
      _ = (q+1) * (factorial q * (q+1)^t) := by ac_rfl
      _ ≤ (t+1) * (factorial t * (q+1)^q) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ac_rfl

end ARFactor

open Nat in
theorem anti_ramsey_partition_factorial_floor (r a b c : ℕ) (h : a+b+c=2*r) :
    (factorial (2*r/3))^3 * (2*r/3+1)^(2*r%3) ≤ factorial a * factorial b * factorial c

:= by
  let q := 2*r/3
  have e : 2*r%3 + (q+q+q) = a+b+c := by unfold q; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q+1)^(q+q+q) by positivity)
  change factorial q ^ 3 * (q+1)^(2*r%3) * (q+1)^(q+q+q) ≤ _
  calc
    _ = factorial q ^ 3 * (q+1)^(a+b+c) := by rw [mul_assoc,← pow_add,e]
    _ = (factorial q * (q+1)^a) * (factorial q * (q+1)^b) *
        (factorial q * (q+1)^c) := by rw [pow_add,pow_add]; ring
    _ ≤ (factorial a * (q+1)^q) * (factorial b * (q+1)^q) *
        (factorial c * (q+1)^q) :=
      Nat.mul_le_mul (Nat.mul_le_mul (ARFactor.support q a) (ARFactor.support q b))
        (ARFactor.support q c)
    _ = _ := by rw [pow_add (q+1) (q+q) q,pow_add (q+1) q q]; ac_rfl

namespace ARWeight
open Nat Finset ARArc
noncomputable section
variable {r k c : ℕ}
def balanced (r : ℕ) := (factorial (2*r/3))^3 * (2*r/3+1)^(2*r%3)
def scale (r k : ℕ) := factorial (k-1) * factorial (r-(k-1))
def price (r k : ℕ) : ℚ := (scale r k : ℚ)^2 / balanced r
def mass (r k a : ℕ) : ℚ := if a = k then 1 else (r.choose a : ℚ)/r.choose (k-1)
def peak (r j : ℕ) := min j (r-j)

lemma bp (r : ℕ) : 0 < balanced r := by
  unfold balanced
  have := factorial_pos (2*r/3)
  positivity
lemma pp (r k : ℕ) : 0 ≤ price r k := div_nonneg (sq_nonneg _)
  (by exact_mod_cast (bp r).le)

lemma count_mul {r a : ℕ} (ha : a ≤ r) :
    r.choose a * factorial a * factorial (r-a) = factorial r :=
  choose_mul_factorial_mul_factorial ha

lemma cost_calc (r a b t : ℕ) (h : a+b+t = r) :
    r.choose b * r.choose t * balanced r ≤ (factorial r)^2 * (r-a).choose b := by
  have H := anti_ramsey_partition_factorial_floor r (r-b) (r-t) (r-a) (by omega)
  have e := count_mul (by omega : b ≤ r-a)
  rw [show r-a-b = t by omega] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (factorial_pos b) (factorial_pos t))
  calc
    _ ≤ r.choose b * r.choose t * (factorial (r-b) * factorial (r-t) * factorial (r-a)) *
        (factorial b * factorial t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ H)
    _ = (r.choose b * factorial b * factorial (r-b)) *
        (r.choose t * factorial t * factorial (r-t)) * factorial (r-a) := by ring
    _ = _ := by
      rw [count_mul (by omega : b ≤ r),count_mul (by omega : t ≤ r),← e]
      ring

lemma mass_nonneg (r k a : ℕ) : 0 ≤ mass r k a := by
  unfold mass; split <;> positivity

lemma limits (hi : 2*k ≤ r) (a : ℕ) (ha : a ≤ k) :
    mass r k a ≤ 1 ∧ mass r k a ≤ (r.choose a : ℚ) / r.choose (k-1) := by
  have n : (0:ℚ) < r.choose (k-1) := by exact_mod_cast choose_pos (by omega : k-1 ≤ r)
  have mono : ∀ i j, i ≤ j → j ≤ k → r.choose i ≤ r.choose j := by
    intro i j h
    induction j,h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h ih =>
      intro l
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  unfold mass
  split
  next e => exact ⟨le_rfl,(one_le_div n).mpr (by exact_mod_cast mono (k-1) a (by omega) ha)⟩
  next e => exact ⟨(div_le_one n).mpr (by exact_mod_cast mono a (k-1) (by omega) (by omega)),le_rfl⟩

lemma norm_cost (hi : 2*k ≤ r) (a j b t v : ℕ) (h : a+b+t = r)
    (ha : a ≤ k) (hj : j ≤ k) (he : r.choose j * r.choose v = r.choose b * r.choose t) :
    mass r k a * mass r k j * frequency r a b * (r.choose v : ℚ) ≤ price r k := by
  have fn : 0 ≤ frequency r a b := by unfold frequency;positivity
  have ma := mass_nonneg r k a
  have mj := mass_nonneg r k j
  have pa := (limits hi a ha).2
  have pj := (limits hi j hj).2
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul pa pj mj (ma.trans pa)) fn)
      (by positivity : (0:ℚ) ≤ r.choose v)) ?_
  have sc : r.choose (k-1) * scale r k = factorial r := by
    unfold scale
    rw [← mul_assoc,count_mul (by omega)]
  have bnd : r.choose j * r.choose v * balanced r ≤
      (r.choose (k-1) * scale r k)^2 * (r-a).choose b := by
    rw [sc,he]; exact cost_calc _ _ _ _ h
  have z : (r.choose j:ℚ) * r.choose v * balanced r ≤
      ((r.choose (k-1):ℚ) * scale r k)^2 * (r-a).choose b := by exact_mod_cast bnd
  have p : (0:ℚ) < r.choose a := by exact_mod_cast choose_pos (by omega : a ≤ r)
  have q : (0:ℚ) < (r-a).choose b := by exact_mod_cast choose_pos (by omega : b ≤ r-a)
  have n : (0:ℚ) < r.choose (k-1) := by exact_mod_cast choose_pos (by omega : k-1 ≤ r)
  have y : (0:ℚ) < balanced r := by exact_mod_cast bp r
  unfold frequency price
  field_simp
  nlinarith only [z]

lemma reflect (r a : ℕ) (ha : a ≤ r) : r.choose (peak r a) = r.choose a := by
  unfold peak
  rcases le_total a (r-a) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,choose_symm ha]

end
end ARWeight

namespace ARCycleEnd
open Finset ARWeight

lemma normalize {r u B t : ℕ} (hu : u ≤ r) (e : r * B = t * r.choose u) :
    (r : ℚ) * (1 / r.choose u) * B = t := by
  have pos : (0 : ℚ) < r.choose u := by exact_mod_cast Nat.choose_pos hu
  rw [mul_one_div, div_mul_eq_mul_div, div_eq_iff pos.ne']
  exact_mod_cast e

/-- On the scale of the middle star, a middle representative costs k.
A smaller representative costs r−k+1, hence at least k+1. -/
lemma unit_charge {r k a : ℕ} (hi : 2*k ≤ r) (hk : 5 ≤ k) (ha : a ≤ k) :
    (k : ℚ) + 1 - (if a = k then 1 else 0) ≤
      (r : ℚ) * (mass r k a / r.choose a) * (r-1).choose (r-k) := by
  have symm : (r-1).choose (r-k) = (r-1).choose (k-1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have er : r-1+1 = r := by omega
  by_cases e : a = k
  · subst a
    have b : r * (r-1).choose (r-k) = k * r.choose k := by
      have z := Nat.add_one_mul_choose_eq (r-1) (k-1)
      rw [er,show k-1+1 = k by omega] at z
      rw [symm,z,Nat.mul_comm (r.choose k)]
    rw [if_pos rfl, show mass r k k = 1 from if_pos rfl, normalize (by omega) b]
    exact le_of_eq (by ring)
  have b : r * (r-1).choose (r-k) = (r-(k-1)) * r.choose (k-1) := by
    have z := Nat.choose_mul_succ_eq (r-1) (k-1)
    rw [er] at z
    rw [symm,Nat.mul_comm r,z,Nat.mul_comm (r.choose (k-1))]
  have pos : (0 : ℚ) < r.choose a := by
    exact_mod_cast Nat.choose_pos (show a ≤ r by omega)
  rw [if_neg e,sub_zero,show mass r k a = (r.choose a : ℚ) / r.choose (k-1) from if_neg e,
    div_right_comm,div_self pos.ne',normalize (by omega) b]
  exact_mod_cast (show k+1 ≤ r-(k-1) by omega)

end ARCycleEnd

open Finset ARWeight ARArc in
theorem anti_ramsey_partition_cycle_end {r k c : ℕ} (hi : 2*k ≤ r ∧ r ≤ 2*k+1)
    (hk : 5 ≤ k) (R : Fin c → Finset (Fin r))
    (lim : ∀ i, 0 < (R i).card ∧ (R i).card ≤ k) (I : Finset (Fin c))
    (ht : ((univ : Finset (Fin c)).filter (fun i => (R i).card = k)).card ≤
      (r-1).choose (r-k))
    (loss : (r : ℚ) * (∑ i ∈ I, ∑ j ∈ I,
        mass r k (R i).card * mass r k (R j).card * cost R i j) *
        ((r-1).choose (r-k) : ℚ) ≤
      (((r-1).choose (r-k) - ((univ : Finset (Fin c)).filter
        (fun i => (R i).card = k)).card : ℕ) : ℚ)) :
    I.card ≤ (r-1).choose (r-k) := by
  have cycle := anti_ramsey_partition_cycle_charge (by omega : 0 < r) hi R I
    (fun i _ => lim i) (fun i => mass r k (R i).card)
    (fun i _ => ⟨mass_nonneg _ _ _,(limits hi.1 _ (lim i).2).1⟩)
  have scaled := mul_le_mul_of_nonneg_right cycle
    (show (0 : ℚ) ≤ (r-1).choose (r-k) by positivity)
  have paid := sum_le_sum (s := I) (fun i _ =>
    ARCycleEnd.unit_charge hi.1 hk (lim i).2)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,← sum_mul,← mul_sum] at paid
  have top : ((I.filter (fun i => (R i).card = k)).card : ℚ) ≤
      ((univ : Finset (Fin c)).filter (fun i => (R i).card = k)).card := by
    exact_mod_cast card_le_card (filter_subset_filter (fun i => (R i).card = k) (subset_univ I))
  rw [Nat.cast_sub ht] at loss
  have bound : (I.card : ℚ) ≤ (r-1).choose (r-k) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℚ)+1 by positivity)
    linarith only [paid,scaled,loss,top]
  exact_mod_cast bound
