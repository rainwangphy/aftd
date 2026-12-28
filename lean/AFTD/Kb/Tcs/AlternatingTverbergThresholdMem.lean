import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.AlternatingTverbergCountBlocks
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_threshold_mem

Topic: combinatorics   Node: 38e43197cfcc

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2, the alternating threshold itself guarantees tolerance t in dimension d.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2, the alternating threshold itself guarantees tolerance t in dimension d. -/
theorem alternating_tverberg_threshold_mem {d r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    alternating_tverberg_tolerant d r t (alternating_tverberg_number d r t) := by
  let m := t + r*((d+1)/2) + 1
  have h : alternating_tverberg_tolerant d r t (m*r) := by
    by_contra bad
    obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
    have hle := alternating_tverberg_count_blocks hr (le_refl (m*r))
      (fun k i => b i < L i (p k)) Y hY hg
      (fun i => order_type_homogeneous_no_alternation p hp (L i) (b i)) 1 (by
        intro k
        obtain ⟨i,hi⟩ := he (p k)
        exact ⟨{i},by simp,by simpa using hi⟩)
    unfold m at hle
    omega
  exact Nat.sInf_mem (s := {n | alternating_tverberg_tolerant d r t n}) ⟨_, h⟩
