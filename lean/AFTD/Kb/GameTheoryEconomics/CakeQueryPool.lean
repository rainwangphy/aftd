import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion

/-!
# cake_query_pool

Topic: fair_division   Node: 61c75ce40b05

Provenance: helper lemma. OP-4191, IN-2663, session 6 of bounded_envy_free_two_intervals. Source goal at https://www.cs.toronto.edu/~nisarg/publication.html under Cake Cutting. Compare arXiv:2405.14068 for verification of fixed programs. The finite rational construction extends the back-and-forth argument of cake_two_intervals_ordered_field_criterion to synthesis at a fixed query budget.

Rational alphabet at round r with linear comparison depth D. Begin at zero and one. One round adds all sums of r+2 terms from the previous alphabet with coefficients from CakeBack.coeff D, all such sums shifted by plus or minus one, and midpoints of any two sums.
-/

def cake_query_pool (D : ℕ) : ℕ → Set ℚ :=
  Nat.rec {0,1} fun r G =>
    let S : Set ℚ := Nat.rec {0} (fun _ H =>
      Set.image2 (· + ·) (Set.image2 (· * ·) (CakeBack.coeff D) G) H) (r+2)
    G ∪ S ∪ ((· + 1) '' S) ∪ ((· - 1) '' S) ∪ Set.image2 (fun x y => (x+y)/2) S S
