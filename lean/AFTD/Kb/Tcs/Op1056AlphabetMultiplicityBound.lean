import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers

/-!
# op1056_alphabet_multiplicity_bound

Topic: combinatorics   Node: ab8e83ae795a

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Round the multiplicity up to a packet of unordered pairs, and charge the agreement cost of all smaller columns.

In any all-powers well-covered product of complete graphs with positive alphabets, the number of coordinates of size q, for q at least two, is at most 3q times one plus the number of coordinates of size below q.
-/

theorem op1056_alphabet_multiplicity_bound (t q : ℕ) (a : Fin t → ℕ) (hq : 2 ≤ q)
    (lo : ∀ i,0 < a i) (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (Finset.univ.filter (fun i => a i=q)).card ≤ 3*q*((Finset.univ.filter (fun i => a i<q)).card+1) := by
  classical
  let b := (Finset.univ.filter (fun i => a i=q)).card
  let L := (Finset.univ.filter (fun i => a i<q)).card
  let p := (q+1).choose 2
  have rate : 3*q ≤ 2*p := by
    dsimp only [p]; rw [Nat.choose_two_right,Nat.add_one_sub_one]
    have h := Nat.mul_le_mul_right q (show 3 ≤ q+1 by omega)
    have even : 2 ∣ (q+1)*q := by
      rcases Nat.even_or_odd q with ⟨k,hk⟩|⟨k,hk⟩
      · exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
      · exact dvd_mul_of_dvd_left ⟨k+1,by omega⟩ _
    rw [Nat.mul_div_cancel' even]; exact h
  by_contra! large
  change 3*q*(L+1)<b at large
  have pos : 0 < p := by omega
  let z := (b-1)/p
  have eq := Nat.mod_add_div (b-1) p
  have rem := Nat.mod_lt (b-1) pos
  change (b-1)%p+p*z=b-1 at eq
  have cap : b ≤ p*(z+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have R := Nat.mul_le_mul_right z rate
  have bz : p*z < b := by omega
  have bpos : 0 < b := by omega
  have fit : q*(z+1+L) < b := by
    rw [Nat.mul_assoc,Nat.mul_assoc] at R
    rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at large
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  exact op1056_mixed_repetition_budget_obstruction t q (z+1) a hq lo (Nat.zero_lt_succ _) fit cap wc
