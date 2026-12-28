import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEndpointCount
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.OrderTypeHomogeneousAfterPass
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_site_by_endpoints

Topic: combinatorics   Node: 2382f0b6e23c

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For d ≥ 1, r ≥ 2, n ≥ d+1 and m(r−1)<n with rd<4m, a failure of the alternating guarantee at zero tolerance gives an insertion witness of the same length.
-/

set_option maxHeartbeats 1600000

/-- For d ≥ 1, r ≥ 2, n ≥ d+1 and m(r−1)<n with rd<4m, a failure of the alternating guarantee at zero tolerance gives an insertion witness of the same length. -/
theorem alternating_tverberg_site_by_endpoints {d n r m : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hn : d+1 ≤ n) (hm : m*(r-1) < n) (hden : r*d < 4*m)
    (bad : ¬ alternating_tverberg_tolerant d r 0 n) :
    alternating_tverberg_insertion_witness d r n := by
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  have good (k : Fin n) (i : Fin r) (hi : k.val%r = i.val) : b i < L i (p k) :=
    hg k i hi (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)])
  by_cases hx : ∃ (k : Fin n) (j : Fin r), ∀ i, i ≠ j → b i < L i (p k)
  · obtain ⟨k,j,hk⟩ := hx
    exact ⟨n,p,Fin.castLEOrderEmb le_rfl,L,b,k,j,hn,hp,he,good,hk⟩
  push Not at hx
  have hle := alternating_tverberg_endpoint_count hd hr hm
    (fun k i => b i < L i (p k)) good
    (fun i => order_type_homogeneous_no_alternation p hp (L i) (b i))
    (fun i => order_type_homogeneous_after_pass hd (by omega) p hp (L i) (b i)) 2 (by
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
