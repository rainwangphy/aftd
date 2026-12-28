import AFTD.Prelude
import AFTD.Kb.Tcs.BernoulliWordProb

/-!
# pattern_overlap_correlation

Topic: combinatorics   Node: 036bb6ae5bb7

Provenance: helper lemma. step towards op_4200_min_cyclic_profile_word_length_seven_ge_thirty_four

Weighted suffix-prefix overlap correlation between two binary words: sum over all overlap lengths k ≤ min |u| |v| with suffix_k(u) = prefix_k(v) of the reciprocal Bernoulli probability (at coin bias p) of the matched prefix of v.
-/

/-- Weighted suffix-prefix overlap correlation: sum of 1/P(prefix_k v) over overlap lengths k with suffix_k u = prefix_k v. -/
noncomputable def pattern_overlap_correlation (p : ℝ) (u v : List Bool) : ℝ := ∑ k ∈ Finset.Icc 1 (min u.length v.length),
    if u.drop (u.length - k) = v.take k
      then (bernoulli_word_prob p (v.take k))⁻¹ else 0
