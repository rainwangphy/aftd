import AFTD.Prelude

/-!
# flat_observable_product_test_arithmetic

Topic: quantum   Node: 399c0ac7a500

Provenance: helper lemma. OP-4066. Final comparison for the two projected product tests at spectral threshold −1/r after the coefficient correction in experiment 85331.

For real g,w,q,x,y with g at least one and w at least 96g/100, the four inequalities 99x/100 ≤ w+1, 64·99y/100 ≤ 3, q ≤ x+q/20+5g/512 and w ≤ y+(1/5+1/64)q+5g/12 are incompatible.
-/

theorem flat_observable_product_test_arithmetic {g w q x y : ℝ}
    (gp : 1 ≤ g) (hw : 96/100*g ≤ w)
    (hx : 99/100*x ≤ w+1) (hy : 64*(99/100)*y ≤ 3)
    (hq : q ≤ x+q/20+5*g/512)
    (hl : w ≤ y+(1/5+1/64)*q+5*g/12) : False := by
  linarith only [gp,hw,hx,hy,hq,hl]
