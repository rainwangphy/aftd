import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.AlternatingTverbergCountBlocks
import AFTD.Kb.Tcs.AlternatingTverbergExtendSite
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_extend_long

Topic: combinatorics   Node: 1edd320f9a89

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2 and n ≥ d+1, if n contains m complete periods with 2m > t + r⌈d/2⌉ and fails to guarantee tolerance t, then n+r fails to guarantee tolerance t+1.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2 and n ≥ d+1, if n contains m complete periods with 2m > t + r⌈d/2⌉ and fails to guarantee tolerance t, then n+r fails to guarantee tolerance t+1. -/
theorem alternating_tverberg_extend_long {d n r t m : ℕ} (hr : 2 ≤ r) (hdn : d+1 ≤ n)
    (hm : m*r ≤ n) (hl : t + r*((d+1)/2) < 2*m)
    (bad : ¬ alternating_tverberg_tolerant d r t n) :
    ¬ alternating_tverberg_tolerant d r (t+1) (n+r) := by
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  by_cases hx : ∃ (k : Fin n) (j : Fin r), ∀ i, i ≠ j → b i < L i (p k)
  · obtain ⟨k,j,hk⟩ := hx
    exact alternating_tverberg_extend_site hr hdn p Y L b hp hY he hg k j hk
  push Not at hx
  have hle := alternating_tverberg_count_blocks hr hm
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
