import AFTD.Prelude
import AFTD.Kb.Tcs.LuLinearFraction

/-!
# lu_paired_straight_count

Topic: graphs   Node: 64c587fc2f68

Provenance: original. Related work: Original paired variant of lu_girth_factor_criterion for counting cycles through a fixed edge, related to Yang, Cai, Zhang and Sun, Counting Girth Cycles in the Graphs D(4,q), Problem 1, https://doi.org/10.3390/axioms15080626. Adapted to an arbitrary specified length.

Given any field F in Type 0 and natural numbers k and n, return Nat.card (zero for an infinite type) of the ordered quadruples (B,Y,Z,K) of three polynomials in F[X] and a scalar in F. Require B monic with natDegree n−1, the degrees of Y and Z strictly below the cast of n−1 in WithBot ℕ (natural subtraction throughout), K nonzero, and B dividing the product (X^n−Y) times Z minus the constant polynomial K. Require both LUFrac.Straight n (X^n−Y) B and LUFrac.Straight n (X^n−Z) B, meaning n nonzero scalar-times-X quotients ending with a nonzero constant and zero. Finally require Y=Z or both k mod 4 = 3 and X times (Z−Y) equal to a scalar multiple of B for some scalar in F.
-/

open Polynomial in
noncomputable def lu_paired_straight_count (F : Type) [Field F] (k n : ℕ) : ℕ := Nat.card {s : F[X] × F[X] × F[X] × F //
    let B := s.1
    let Y := s.2.1
    let Z := s.2.2.1
    let K := s.2.2.2
    B.Monic ∧ B.natDegree = n-1 ∧ Y.degree < ↑(n-1) ∧ Z.degree < ↑(n-1) ∧
    K ≠ 0 ∧ B ∣ (X^n-Y)*Z - C K ∧
    LUFrac.Straight n (X^n-Y) B ∧ LUFrac.Straight n (X^n-Z) B ∧
    (Y = Z ∨ (k % 4 = 3 ∧ ∃ a : F, X*(Z-Y) = C a * B))}
