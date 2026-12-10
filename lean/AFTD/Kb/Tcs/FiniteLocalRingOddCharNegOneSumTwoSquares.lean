import AFTD.Prelude
import AFTD.Kb.Tcs.OddCharTwoIsUnit

/-!
# finite_local_ring_odd_char_neg_one_sum_two_squares

Topic: information   Node: 52f72920e806

Provenance: formalization of a published result. Source: arXiv:2612.11326 Lemma 3.1

In any nontrivial finite local commutative ring of odd characteristic, -1 is a sum of two squares.
-/

open IsLocalRing

lemma finite_local_ring_odd_char_neg_one_sum_two_squares_sq_root
    {R : Type*} [CommRing R] [Finite R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) (w : R) (hw : w - 1 ∈ maximalIdeal R) :
    ∃ u : R, u ^ 2 = w := by
  let S := {x : R // x - 1 ∈ maximalIdeal R}
  have : Finite S := Subtype.finite
  let f : S → S := fun ⟨x, hx⟩ => ⟨x ^ 2, by
    have : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hx⟩
  have hf_inj : Function.Injective f := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ h
    have h : u ^ 2 = v ^ 2 := Subtype.ext_iff.mp h
    have hdiff : (u - v) * (u + v) = 0 := by linear_combination h
    have hsum_not_mem : u + v ∉ maximalIdeal R := by
      intro h_mem
      have h2mem : (2 : R) ∈ maximalIdeal R := by
        have : (2 : R) = (u + v) - (u - 1) - (v - 1) := by ring
        rw [this]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ h_mem hu) hv
      rw [mem_maximalIdeal, mem_nonunits_iff] at h2mem
      exact h2mem h2
    have hunit : IsUnit (u + v) := by
      rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at hsum_not_mem
    rcases isUnit_iff_exists_inv.mp hunit with ⟨inv, hinv⟩
    have heq : u = v := sub_eq_zero.mp (by
      calc u - v = (u - v) * ((u + v) * inv) := by rw [hinv, mul_one]
        _ = (u - v) * (u + v) * inv := by rw [mul_assoc]
        _ = 0 := by rw [hdiff, zero_mul])
    exact Subtype.ext heq
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  obtain ⟨⟨u, hu⟩, hu_eq⟩ := hf_surj ⟨w, hw⟩
  have hu_eq' : u ^ 2 = w := Subtype.ext_iff.mp hu_eq
  exact ⟨u, hu_eq'⟩

lemma finite_local_ring_odd_char_neg_one_sum_two_squares_lift
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (h2 : IsUnit (2 : R)) (x y : R)
    (h_res : residue R (x ^ 2 + y ^ 2) = -1) (hx : IsUnit x) :
    ∃ a b : R, a ^ 2 + b ^ 2 = -1 := by
  have hx2 : IsUnit (x ^ 2) := IsUnit.pow 2 hx
  rcases isUnit_iff_exists_inv.mp hx2 with ⟨x2_inv, hx2_inv⟩
  let w := (-1 - y ^ 2) * x2_inv
  have hw : w - 1 ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hw_res : residue R w = residue R (-1 - y ^ 2) * residue R x2_inv := by
      exact map_mul (residue R) _ _
    have hx2_res : residue R (x ^ 2) * residue R x2_inv = 1 := by
      rw [← map_mul, hx2_inv, map_one]
    have hneg1_res : residue R (-1 - y ^ 2) = residue R (x ^ 2) := by
      have h : residue R (x ^ 2 + y ^ 2) = -1 := h_res
      rw [map_add] at h
      rw [map_sub, map_neg, map_one]
      linear_combination -h
    have hw_one : residue R w = 1 := by
      rw [hw_res, hneg1_res, hx2_res]
    change residue R (w - 1) = 0
    rw [map_sub, hw_one, map_one, sub_self]
  obtain ⟨v, hv⟩ := finite_local_ring_odd_char_neg_one_sum_two_squares_sq_root h2 w hw
  use v * x, y
  calc (v * x) ^ 2 + y ^ 2 = v ^ 2 * x ^ 2 + y ^ 2 := by ring
    _ = ((-1 - y ^ 2) * x2_inv) * x ^ 2 + y ^ 2 := by rw [hv]
    _ = (-1 - y ^ 2) * (x2_inv * x ^ 2) + y ^ 2 := by ring
    _ = (-1 - y ^ 2) * 1 + y ^ 2 := by rw [mul_comm x2_inv, hx2_inv]
    _ = -1 := by ring

/-- In a finite local commutative ring of odd characteristic, -1 is a sum of two squares. -/
theorem finite_local_ring_odd_char_neg_one_sum_two_squares
    {R : Type*} [CommRing R] [Nontrivial R] [Finite R] [IsLocalRing R] (h_odd : Odd (ringChar R)) :
    ∃ a b : R, a ^ 2 + b ^ 2 = -1 := by
  have h2 : IsUnit (2 : R) := odd_char_two_isUnit h_odd
  have : Finite (IsLocalRing.ResidueField R) := Quotient.finite _
  have hp : ringChar (IsLocalRing.ResidueField R) ≠ 0 :=
    CharP.char_ne_zero_of_finite (IsLocalRing.ResidueField R) (ringChar (IsLocalRing.ResidueField R))
  have : NeZero (ringChar (IsLocalRing.ResidueField R)) := ⟨hp⟩
  obtain ⟨a_nat, b_nat, hab⟩ :=
    CharP.sq_add_sq (IsLocalRing.ResidueField R) (ringChar (IsLocalRing.ResidueField R)) (-1)
  have hab_cast : ((a_nat : IsLocalRing.ResidueField R) ^ 2 + (b_nat : IsLocalRing.ResidueField R) ^ 2) = -1 := by
    simpa using hab
  let a : R := a_nat
  let b : R := b_nat
  have hab_res : IsLocalRing.residue R (a ^ 2 + b ^ 2) = -1 := by
    have h_a : IsLocalRing.residue R a = (a_nat : IsLocalRing.ResidueField R) := map_natCast (IsLocalRing.residue R) a_nat
    have h_b : IsLocalRing.residue R b = (b_nat : IsLocalRing.ResidueField R) := map_natCast (IsLocalRing.residue R) b_nat
    rw [map_add, map_pow, map_pow, h_a, h_b]
    exact hab_cast
  have h_unit_cases : IsUnit a ∨ IsUnit b := by
    by_contra! h_not
    have ha_mem : a ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact h_not.1
    have hb_mem : b ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact h_not.2
    have ha_zero : IsLocalRing.residue R a = 0 := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem] at ha_mem
    have hb_zero : IsLocalRing.residue R b = 0 := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem] at hb_mem
    have h_contra : (0 : IsLocalRing.ResidueField R) = -1 := by
      calc (0 : IsLocalRing.ResidueField R) = 0 ^ 2 + 0 ^ 2 := by ring
        _ = (IsLocalRing.residue R a) ^ 2 + (IsLocalRing.residue R b) ^ 2 := by rw [ha_zero, hb_zero]
        _ = IsLocalRing.residue R (a ^ 2 + b ^ 2) := by rw [map_add, map_pow, map_pow]
        _ = -1 := hab_res
    have hone_zero : (1 : IsLocalRing.ResidueField R) = 0 := by
      calc (1 : IsLocalRing.ResidueField R) = -(-1 : IsLocalRing.ResidueField R) := by ring
        _ = -(0 : IsLocalRing.ResidueField R) := by rw [← h_contra]
        _ = 0 := by ring
    exact one_ne_zero hone_zero
  rcases h_unit_cases with ha | hb
  · exact finite_local_ring_odd_char_neg_one_sum_two_squares_lift h2 a b hab_res ha
  · have hab_res_comm : IsLocalRing.residue R (b ^ 2 + a ^ 2) = -1 := by
      rw [add_comm]
      exact hab_res
    exact finite_local_ring_odd_char_neg_one_sum_two_squares_lift h2 b a hab_res_comm hb
