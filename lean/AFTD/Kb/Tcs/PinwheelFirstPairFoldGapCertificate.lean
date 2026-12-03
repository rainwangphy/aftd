import AFTD.Prelude

/-!
# pinwheel_first_pair_fold_gap_certificate

Topic: algorithms   Node: fdfb4f35f678

Provenance: helper lemma. Finite certificate for the four-team exception reduction in OP-2742; experiment 48453.

For positive team sizes below their periods 2 ≤ a < b < 15, the stated integer certificate holds: either the two teams alone have density at least 13/12, one folded contribution already reaches 13/12, or one of the two rounded-fold gaps yields a cutoff of 120 on the third period.
-/

namespace PinwheelFoldCertificate

def firstPairBound (a b x y : ℕ) : Prop :=
  let qa := (b * (a-x) + a - 1) / a
  let qb := (a * (b-y) + b - 1) / b
  let r1 : ℤ := 13*(qa : ℤ) - 12*y
  let r2 : ℤ := 13*(qb : ℤ) - 12*x
  let t : ℤ := 139*(a : ℤ)*b - 120*(x : ℤ)*b - 120*(y : ℤ)*a
  12*((x : ℤ)*b+(y : ℤ)*a) ≥ 13*(a : ℤ)*b ∨ r1 ≤ 0 ∨ r2 ≤ 0 ∨
    (a : ℤ)*b*r1 ≤ 12*(qa : ℤ)*t - 120*(b : ℤ)*(a-x : ℕ)*r1 ∨
    (a : ℤ)*b*r2 ≤ 12*(qb : ℤ)*t - 120*(a : ℤ)*(b-y : ℕ)*r2
end PinwheelFoldCertificate

theorem pinwheel_first_pair_fold_gap_certificate : ∀ (a b x y : Fin 15), 2 ≤ a.val → a.val < b.val → 0 < x.val → x.val < a.val → 0 < y.val → y.val < b.val → PinwheelFoldCertificate.firstPairBound a.val b.val x.val y.val := by
  intro a
  fin_cases a <;> unfold PinwheelFoldCertificate.firstPairBound <;> decide
