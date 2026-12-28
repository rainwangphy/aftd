import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.AlternatingTverbergCountBlocks
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_insertion_of_failure

Topic: combinatorics   Node: b25aefcadc4f

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2 and t > r⌈d/2⌉, failure of tolerance t on n+rt points gives an insertion witness of length n.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2 and t > r⌈d/2⌉, failure of tolerance t on n+rt points gives an insertion witness of length n. -/
theorem alternating_tverberg_insertion_of_failure {d n r t : ℕ} (hr : 2 ≤ r)
    (ht : r*((d+1)/2) < t)
    (bad : ¬ alternating_tverberg_tolerant d r t (n+r*t)) :
    alternating_tverberg_insertion_witness d r n := by
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  obtain ⟨f,hf,hf'⟩ := alternating_tverberg_tolerance_upper_bound_subsequence r t n hr Y hY
  have hx : ∃ (k : Fin (n+r*t)) (j : Fin r), ∀ i, i ≠ j → b i < L i (p k) := by
    by_contra! hx
    have hle := alternating_tverberg_count_blocks hr
      (show t*r ≤ n+r*t by rw [Nat.mul_comm]; omega)
      (fun k i => b i < L i (p k)) Y hY hg
      (fun i => order_type_homogeneous_no_alternation p hp (L i) (b i)) 2 (by
        intro k
        obtain ⟨i,hi⟩ := he (p k)
        obtain ⟨j,hji,hj⟩ := hx k i
        refine ⟨{j,i}, by simp [hji], ?_⟩
        intro l hl
        simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl
        · exact not_lt.mpr hj
        · exact not_lt.mpr hi)
    omega
  obtain ⟨k,j,hk⟩ := hx
  refine ⟨_,p,f,L,b,k,j,?_,hp,he,?_,hk⟩
  · have h1 := Nat.mul_le_mul_right ((d+1)/2) hr
    have h2 := Nat.mul_le_mul_right t hr
    omega
  · intro a i h
    exact hg _ _ ((hf a).trans h) (hf' a)
