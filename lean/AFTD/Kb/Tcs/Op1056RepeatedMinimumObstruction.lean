import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers

/-!
# op1056_repeated_minimum_obstruction

Topic: combinatorics   Node: 0153313dda14

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Choose the collision budget from the number of minimum columns and apply the diagonal packing obstruction.

Let q be at least two. If all alphabet sizes are at least q and more than q of them equal q, with the case of exactly four occurrences of q=2 excluded, then some positive power of the product of the corresponding complete graphs has maximal independent sets of different sizes.
-/

private theorem diagonal_budget (q b : ℕ) (hq : 2 ≤ q) (hb : q < b)
    (except : q ≠ 2 ∨ b ≠ 4) :
    ∃ m, 0 < m ∧ q*m < b ∧ b ≤ (q+1).choose 2*m := by
  let m := (b-1)/q
  have pos : 0 < m := Nat.div_pos (by omega) (by omega)
  have div := Nat.mod_add_div (b-1) q
  have rem := Nat.mod_lt (b-1) (by omega : 0 < q)
  change (b-1)%q+q*m=b-1 at div
  refine ⟨m,pos,by omega,?_⟩
  by_cases bin : q=2
  · subst q
    norm_num at *
    omega
  · have cap : 2*q ≤ (q+1).choose 2 := by
      rw [Nat.choose_two_right]
      simp only [Nat.add_one_sub_one]
      have H := Nat.mul_le_mul_right q (show 4 ≤ q+1 by omega)
      omega
    have hq' := Nat.mul_le_mul_left q pos
    have H := Nat.mul_le_mul_right m cap
    rw [Nat.mul_assoc] at H
    simp only [Nat.mul_one] at hq'
    omega

theorem op1056_repeated_minimum_obstruction (t q : ℕ) (a : Fin t → ℕ) (hq : 2 ≤ q)
    (lo : ∀ i, q ≤ a i)
    (many : q < (Finset.univ.filter (fun i => a i=q)).card)
    (except : q ≠ 2 ∨ (Finset.univ.filter (fun i => a i=q)).card ≠ 4) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  obtain ⟨m,hm,hb,hc⟩ := diagonal_budget q _ hq many except
  apply op1056_mixed_repetition_budget_obstruction t q m a hq (fun i => by have := lo i; omega) hm _ hc
  simpa [show (Finset.univ.filter (fun i => a i<q))=∅ from
    Finset.filter_eq_empty_iff.mpr (fun i _ => (lo i).not_gt)] using hb
