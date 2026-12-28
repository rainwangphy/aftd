import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSiteByEndpoints
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_of_endpoint_length

Topic: combinatorics   Node: 4807adfa9e86

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For d ≥ 1 and r ≥ 2 an insertion witness of any length n ≥ d+1 with m(r−1) ≤ n and rd < 4m suffices for exact additivity at all tolerances.
-/

set_option maxHeartbeats 1600000

/-- For d ≥ 1 and r ≥ 2 an insertion witness of any length n ≥ d+1 with m(r−1) ≤ n and rd < 4m suffices for exact additivity at all tolerances. -/
theorem alternating_tverberg_of_endpoint_length {d r n m : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hn : d+1 ≤ n) (hm : m*(r-1) ≤ n) (hden : r*d < 4*m)
    (hw : alternating_tverberg_insertion_witness d r n) (t : ℕ) :
    alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  suffices h : alternating_tverberg_insertion_witness d r (alternating_tverberg_number d r 0 - 1)
    from (alternating_tverberg_insertion_iff hd hr).mpr h t
  by_cases h : alternating_tverberg_number d r 0 - 1 ≤ n
  · obtain ⟨l,p,f,L,b,site,c,hp,hq,he,hg,hs⟩ := hw
    refine ⟨l,p,(Fin.castLEOrderEmb h).trans f,L,b,site,c,hp,hq,he,?_,hs⟩
    exact fun k i hi => hg _ i hi
  refine alternating_tverberg_site_by_endpoints hd hr (by omega) (hm.trans_lt (by omega)) hden ?_
  intro ht
  have : alternating_tverberg_number d r 0 ≤ alternating_tverberg_number d r 0 - 1 :=
    Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r 0 n}) ht
  omega
