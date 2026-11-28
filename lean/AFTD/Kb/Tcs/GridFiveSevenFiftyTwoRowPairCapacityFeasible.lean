import AFTD.Prelude
import AFTD.Kb.Tcs.GridFiveSevenProjectedWitness
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.BoxPattern
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.C

/-!
# grid_five_seven_fifty_two_row_pair_capacity_feasible

Topic: combinatorics   Node: 3e2f321c1507

Provenance: helper lemma. OP-1867: row-pair/color projection counterexample, experiment 43995, related to arXiv:2611.19635 section 6.

There is a fifty-two-layer binary five-by-seven coloring in which each layer has exactly eight monochromatic rectangles, and, for each row pair and color, the total number of such rectangles counted with multiplicity is at most twenty-one. This does not assert that the coloring is box-free.
-/

set_option maxHeartbeats 3000000

/-- Packed 1820-bit encoding of the fifty-two-by-seven table of column bit-vectors. -/
def grid_five_seven_fifty_two_row_pair_capacity_feasible_packed : Nat :=
  57848113784968052606067852212059347867792786711539426730437992185998066129675879659638901426404714793624798202233979055396292924203781453662656723334155014606675405898451116220536061801795641177224803180852190770746339451718061692364081719833172285752129786230422020661639582426192726823878412538726706973655435888169128518265610169615086500608255244968707053259887471055746374550808288652715899299628560305022449010945574942084429424315072206198367025542673515008265962867221857125143412410419965911698755356793727397144577297422886307886122252451

/-- The fifty-two-layer binary five-by-seven witness colouring, decoded from the packed Nat. -/
def grid_five_seven_fifty_two_row_pair_capacity_feasible_witness :
    Fin 5 → Fin 7 → Fin 52 → Bool :=
  fun x y z =>
    grid_five_seven_fifty_two_row_pair_capacity_feasible_packed.testBit
      (5 * (z.val * 7 + y.val) + x.val)

/-- Each layer of the witness has exactly eight monochromatic rectangles. -/
theorem grid_five_seven_fifty_two_row_pair_capacity_feasible_card :
    ∀ z : Fin 52,
      (layer_mono grid_five_seven_fifty_two_row_pair_capacity_feasible_witness z).card = 8 := by
  decide

/-- For each row pair and colour, the total number of monochromatic rectangles is at most 21. -/
theorem grid_five_seven_fifty_two_row_pair_capacity_feasible_cap :
    ∀ x₁ x₂ : Fin 5, x₁ < x₂ → ∀ c : Bool,
      (∑ z : Fin 52, ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p =>
        p.1 < p.2 ∧
        grid_five_seven_fifty_two_row_pair_capacity_feasible_witness x₁ p.1 z = c ∧
        grid_five_seven_fifty_two_row_pair_capacity_feasible_witness x₁ p.2 z = c ∧
        grid_five_seven_fifty_two_row_pair_capacity_feasible_witness x₂ p.1 z = c ∧
        grid_five_seven_fifty_two_row_pair_capacity_feasible_witness x₂ p.2 z = c)).card) ≤ 21 := by
  decide

theorem grid_five_seven_fifty_two_row_pair_capacity_feasible :
  ∃ f : Fin 5 → Fin 7 → Fin 52 → Bool,
    (∀ z, (layer_mono f z).card = 8) ∧
    ∀ x₁ x₂ : Fin 5, x₁ < x₂ → ∀ c : Bool,
      (∑ z : Fin 52, ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p =>
        p.1 < p.2 ∧ f x₁ p.1 z = c ∧ f x₁ p.2 z = c ∧
        f x₂ p.1 z = c ∧ f x₂ p.2 z = c)).card) ≤ 21 := ⟨grid_five_seven_fifty_two_row_pair_capacity_feasible_witness,
   grid_five_seven_fifty_two_row_pair_capacity_feasible_card,
   grid_five_seven_fifty_two_row_pair_capacity_feasible_cap⟩
