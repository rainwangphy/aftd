import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalEndpointTie

/-!
# bonsai_terminal_half_span

Topic: combinatorics   Node: 7ad6380b5f59

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3436 harvest of the order-13 obstruction in IN-2536, experiments 80204 and 92639. Uses the graft recurrence in bonsai_terminal_endpoint_tie.

The specified pair of order-13 products of forest forms has difference (y−x) times the displayed four columns, at x exponents 7 through 10. The identity holds in integer polynomials. For rational weights a,b,c on rows one through three, killing both columns strictly below the mean exponent is equivalent to a=b=c. The same holds for the two columns strictly above it. Thus either half spans the whole column space over the rationals.
-/

open BonsaiFlip in
theorem bonsai_terminal_half_span :
    (∀ x y : Polynomial ℤ,
      let l := y+x-1
      let p := cap x y 1 l
      let v := l * cap x y 3 (cap x y 2 p)
      let w := cap x y 4 (p^2)
      cap x y 5 w * cap x y 6 (cap x y 5 v) - cap x y 5 v * cap x y 6 (cap x y 5 w) =
       (y-x)*(x^7*(y^3-y^2)+x^8*(-2*y^3+3*y^2-y)+x^9*(y^3-3*y^2+2*y)+x^10*(y^2-y))) ∧
    (∀ a b c : ℚ,
      ((c-b=0 ∧ -2*c+3*b-a=0) ↔ (a=b ∧ b=c)) ∧
      ((c-3*b+2*a=0 ∧ b-a=0) ↔ (a=b ∧ b=c))) := by
  constructor
  · intro x y l p v w
    have vw : v-w = -x*(x-1)*(y-1)*(y-x)*(x+y) := by
      unfold v w p l cap
      ring
    calc
      _ = -(x-1)*x^6*y*(v-w) := by unfold cap; ring
      _ = _ := by rw [vw]; ring
  · intro a b c
    constructor <;> constructor <;> rintro ⟨e,f⟩ <;> constructor <;> linarith
