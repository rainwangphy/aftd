import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergDenseSite
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_of_site_length

Topic: combinatorics   Node: 267fe607d2e0

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For any d ≥ 1, r ≥ 2 and n ≥ d+1, an insertion witness of length n implies additivity at every tolerance if some m satisfies m(r−1) ≤ n and r(d+2) < 4m+2+r.
-/

set_option maxHeartbeats 1600000

/-- For any d ≥ 1, r ≥ 2 and n ≥ d+1, an insertion witness of length n implies additivity at every tolerance if some m satisfies m(r−1) ≤ n and r(d+2) < 4m+2+r. -/
theorem alternating_tverberg_of_site_length {d r n m : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hn : d+1 ≤ n) (hm : m*(r-1) ≤ n) (hden : r*(d+2) < 4*m+2+r)
    (hw : alternating_tverberg_insertion_witness d r n) (t : ℕ) :
    alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  suffices h : alternating_tverberg_insertion_witness d r (alternating_tverberg_number d r 0 - 1)
    from (alternating_tverberg_insertion_iff hd hr).mpr h t
  by_cases h : alternating_tverberg_number d r 0 - 1 ≤ n
  · obtain ⟨l,p,f,L,b,site,c,hp,hq,he,hg,hs⟩ := hw
    refine ⟨l,p,(Fin.castLEOrderEmb h).trans f,L,b,site,c,hp,hq,he,?_,hs⟩
    exact fun k i hi => hg _ i hi
  refine alternating_tverberg_dense_site hr (by omega) (hm.trans_lt (by omega)) hden ?_
  intro ht
  have : alternating_tverberg_number d r 0 ≤ alternating_tverberg_number d r 0 - 1 :=
    Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r 0 n}) ht
  omega
