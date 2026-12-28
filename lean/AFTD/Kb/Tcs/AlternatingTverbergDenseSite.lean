import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSampleCount
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_dense_site

Topic: combinatorics   Node: 72f8ef46d693

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2 and n ≥ d+1 with m(r−1)<n and r(d+2)<4m+2+r, failure of the zero-tolerance guarantee on n points gives an insertion witness of length n.
-/

set_option maxHeartbeats 1600000

/-- For r ≥ 2 and n ≥ d+1 with m(r−1)<n and r(d+2)<4m+2+r, failure of the zero-tolerance guarantee on n points gives an insertion witness of length n. -/
theorem alternating_tverberg_dense_site {d n r m : ℕ} (hr : 2 ≤ r)
    (hn : d+1 ≤ n) (hm : m*(r-1) < n) (hden : r*(d+2) < 4*m+2+r)
    (bad : ¬ alternating_tverberg_tolerant d r 0 n) :
    alternating_tverberg_insertion_witness d r n := by
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  have good (k : Fin n) (i : Fin r) (hi : k.val%r = i.val) : b i < L i (p k) :=
    hg k i hi (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)])
  by_cases hx : ∃ (k : Fin n) (j : Fin r), ∀ i, i ≠ j → b i < L i (p k)
  · obtain ⟨k,j,hk⟩ := hx
    exact ⟨n,p,Fin.castLEOrderEmb le_rfl,L,b,k,j,hn,hp,he,good,hk⟩
  push Not at hx
  have hle := alternating_tverberg_sample_count hr hm
    (fun k i => b i < L i (p k)) good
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
