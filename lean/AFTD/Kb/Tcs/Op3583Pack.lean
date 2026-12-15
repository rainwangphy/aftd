import AFTD.Prelude

/-!
# op3583_pack

Topic: combinatorics   Node: b1c65c957fe1

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

A packing of a polynomial with natural coefficients in three real arguments is a finite family of monomials of respective first and second degrees at most a and b. Its value v is their sum, p is the sum of 2 raised to 160 times the mixed-radix index i+8j+320k of each monomial, and m counts the monomials with multiplicity.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def op3583_pack (x y z : ℝ) (a b : ℕ) (v : ℝ) (p m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (i j k : ι → ℕ),
    (∀ l, i l ≤ a) ∧ (∀ l, j l ≤ b) ∧
    v = ∑ l, x^(i l) * y^(j l) * z^(k l) ∧
    p = ∑ l, ((2:ℕ)^160)^(i l + 8*j l + 320*k l) ∧
    m = Fintype.card ι
