import AFTD.Prelude
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M

/-!
# lu_five_seven_multipliers

Topic: graphs   Node: 9d319f51e31d

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For any field F with 2 nonzero, if 5 is a square in F then 5 is a multiplier for palindromic pure Jacobi lists. If −7 is a square in F then 7 is such a multiplier. This means that for every positive length admitting a valid palindrome the multiplied length admits one as well.
-/

namespace LUFold
open Polynomial LUJac
variable {F : Type} [Field F]

lemma trace5 (h2 : (2:F) ≠ 0) (b c : F) (hb : b^2=b+1) (hc : 2*c=1-b) :
    (P X [c,-1,b+1,-1,c]).trace = X^5 := by
  have hb' := congrArg (C : F →+* F[X]) hb
  have hc' := congrArg (C : F →+* F[X]) hc
  have h2' : (2:F[X]) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h2
  simp [P,LUJac.M,Matrix.trace_fin_two,map_ofNat] at hb' hc' ⊢
  apply mul_left_cancel₀ h2'
  linear_combination -2*X*(-C b + X^2)*hc' - 2*X*hb'

lemma trace7 (h2 : (2:F) ≠ 0) (b c d : F) (hb : b^2=b-2) (hc : 2*c=1-b) (hd : 2*d=b) :
    (P X [c,d,d,-b-1,d,d,c]).trace = X^7 := by
  have hb' := congrArg (C : F →+* F[X]) hb
  have hc' := congrArg (C : F →+* F[X]) hc
  have hd' := congrArg (C : F →+* F[X]) hd
  have h2' : (2:F[X]) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h2
  simp [P,LUJac.M,Matrix.trace_fin_two,map_ofNat] at hb' hc' hd' ⊢
  apply mul_left_cancel₀ (mul_ne_zero h2' h2')
  linear_combination -4*X*(-C d+X^2)*(C b-2*C d+X^2+1)*hc'
    - X*(-(C b)^2-6*C b*C d+6*C b*X^2+C b-8*C d*X^2+2*C d+8*X^4-2*X^2-2)*hd'
    - X*(-C b+2*X^2)*hb'

lemma five (h2 : (2:F) ≠ 0) (b : F) (hb : b^2=b+1) : Multiplier F 5 := by
  have h0 : b ≠ 0 := by intro h;subst b;simp at hb
  have h1 : 1-b ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hb
    simp at hb
  let c := (1/2:F)*(1-b)
  have he : Fold (1/2:F) [c,-1,b+1,-1,c] := by
    have hu := Fold.wrap (1/2:F) (Fold.wrap b (Fold.single b))
    rw [show b*(1-b)= -1 by linear_combination -hb,← pow_two,hb] at hu
    exact hu
  have hz : ∀ t ∈ [c,-1,b+1,-1,c], t ≠ 0 := by
    have hh' : b+1 ≠ 0 := hb ▸ pow_ne_zero 2 h0
    simp [c,h1,h2,hh']
  exact lu_reflected_multiplier h2 _ he hz (trace5 h2 b c hb (by unfold c;field_simp))

lemma seven (h2 : (2:F) ≠ 0) (b : F) (hb : b^2=b-2) : Multiplier F 7 := by
  have h0 : b ≠ 0 := by intro h;subst b;simp [h2] at hb
  have h1 : 1-b ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hb
    apply h2
    linear_combination hb
  have hh : (1:F)-1/2=1/2 := by field_simp;ring
  let c := (1/2:F)*(1-b)
  let d := (1/2:F)*b
  have ht : (1-b)*(1-b) = -b-1 := by linear_combination hb
  have he : Fold (1/2:F) [c,d,d,-b-1,d,d,c] := by
    have hu := Fold.wrap (1/2:F) (Fold.wrap b (Fold.wrap (1/2:F) (Fold.single (1-b))))
    rw [ht,sub_sub_cancel,hh,mul_comm b (1/2)] at hu
    exact hu
  have hz : ∀ t ∈ [c,d,d,-b-1,d,d,c], t ≠ 0 := by
    have hh' : -b-1 ≠ 0 := ht ▸ mul_ne_zero h1 h1
    simp [c,d,h0,h1,h2,hh']
  exact lu_reflected_multiplier h2 _ he hz
    (trace7 h2 b c d hb (by unfold c;field_simp) (by unfold d;field_simp))
end LUFold

open LUFold in
theorem lu_five_seven_multipliers {F : Type} [Field F] (h2 : (2:F) ≠ 0) :
    (IsSquare (5:F) → Multiplier F 5) ∧ (IsSquare (-(7:F)) → Multiplier F 7) := by
  constructor
  · rintro ⟨z,hz⟩
    apply five h2 ((1+z)/2)
    field_simp
    linear_combination -hz
  · rintro ⟨z,hz⟩
    apply seven h2 ((1+z)/2)
    field_simp
    linear_combination -hz
