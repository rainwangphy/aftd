import AFTD.Prelude
import AFTD.Kb.Tcs.ParkingFunctions
import AFTD.Kb.Tcs.ParkingFunctionCount

/-!
# parking_function_count_eq_zero_of_lt

Topic: combinatorics   Node: eb6943d45783

Provenance: helper lemma. folklore

For any natural numbers $n$ and $k$ with $k < n$, the number of parking functions of length $n$ whose entries sum to $k$ is zero (`parking_function_count n k = 0`).
-/

/-- The count of parking functions of length n with sum k is 0 when k < n. -/
theorem parking_function_count_eq_zero_of_lt (n k : ℕ) (hk : k < n) :
    parking_function_count n k = 0 := by
  unfold parking_function_count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha
  unfold parking_functions at ha
  rw [Finset.mem_filter] at ha
  have hpi := ha.1
  rw [Fintype.mem_piFinset] at hpi
  intro hsum
  have h_le : ∀ i : Fin n, 1 ≤ a i := by
    intro i
    have hi := hpi i
    rw [Finset.mem_Icc] at hi
    exact hi.1
  have h_sum_ge : n ≤ ∑ i : Fin n, a i := by
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, a i := Finset.sum_le_sum (fun i _ => h_le i)
  omega
