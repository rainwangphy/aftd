import AFTD.Prelude

/-!
# op1056_modular_bad_difference

Topic: combinatorics   Node: 054d61ead84b

Provenance: helper lemma. OP-1056, reduction for the systematic modular checks in five coordinates.

A signed-difference obstruction with integer parameters A,B,C,d,m,k,x. It is the disjunction of six patterns. (1) 1≤x≤C and kx is m or 2m. (2) 1≤x≤A and (k−1)x=m. (3) 1≤x≤B and (k−2)x=m. (4) 1≤x≤A, 1≤d−x≤B and x+2(d−x) is m or 2m. (5) 1≤x≤A, 1≤d−x≤C and x+k(d−x) is m or 2m. (6) 1≤x≤B, 1≤d−x≤C and 2x+k(d−x) is m or 2m.
-/

def op1056_modular_bad_difference (A B C d m k x : ℤ) : Prop :=
  (1 ≤ x ∧ x ≤ C ∧ (k*x=m ∨ k*x=2*m)) ∨
  (1 ≤ x ∧ x ≤ A ∧ (k-1)*x=m) ∨
  (1 ≤ x ∧ x ≤ B ∧ (k-2)*x=m) ∨
  (1 ≤ x ∧ x ≤ A ∧ 1 ≤ d-x ∧ d-x ≤ B ∧
    (x+2*(d-x)=m ∨ x+2*(d-x)=2*m)) ∨
  (1 ≤ x ∧ x ≤ A ∧ 1 ≤ d-x ∧ d-x ≤ C ∧
    (x+k*(d-x)=m ∨ x+k*(d-x)=2*m)) ∨
  (1 ≤ x ∧ x ≤ B ∧ 1 ≤ d-x ∧ d-x ≤ C ∧
    (2*x+k*(d-x)=m ∨ 2*x+k*(d-x)=2*m))
