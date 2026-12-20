import AFTD.Prelude

/-!
# schur_triangle_exponent

Topic: quantum   Node: a08654e69045

Provenance: helper lemma. step towards schur_full_order_linear_deficit

schur_triangle_exponent is the 6 by 6 table of exponents of schur_phase_eta giving the six triangle-gadget atoms: row i lists the exponent of coordinate i over the six atoms a; row 0 is constantly 0 so coordinate 0 is normalized to 1.
-/

/-- Exponent table of the six triangle-gadget atoms: entry (i,a) is the exponent of schur_phase_eta in coordinate i of atom a. -/
def schur_triangle_exponent : Matrix (Fin 6) (Fin 6) ℕ := !![0,0,0,0,0,0;
     2,10,10,8,2,4;
     10,2,8,10,4,2;
     10,2,2,1,10,11;
     2,10,1,2,11,10;
     3,9,0,6,0,6]
