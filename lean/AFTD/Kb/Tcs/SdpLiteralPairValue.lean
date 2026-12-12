import AFTD.Prelude

/-!
# sdp_literal_pair_value

Topic: approximation   Node: 4afe93c22a35

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, equation (1) and Appendix A.1 (sdpPairP, with litVec unfolded)

With n d : ℕ implicit, takes in this order v0 : Fin d → ℝ, v : Fin n → Fin d → ℝ and two literals l1 l2 : Fin n × Bool, and returns the real number (1 + dotProduct v0 w1 + dotProduct v0 w2 + dotProduct w1 w2) / 4, where w1 is v l1.1 if l1.2 = true and -(v l1.1) if l1.2 = false, and w2 is v l2.1 if l2.2 = true and -(v l2.1) if l2.2 = false. No hypothesis on the vectors is part of the definition.
-/

noncomputable def sdp_literal_pair_value {n d : ℕ} (v0 : Fin d → ℝ) (v : Fin n → Fin d → ℝ) (l1 l2 : Fin n × Bool) : ℝ :=
  (1 + dotProduct v0 (if l1.2 then v l1.1 else -v l1.1) + dotProduct v0 (if l2.2 then v l2.1 else -v l2.1) +
    dotProduct (if l1.2 then v l1.1 else -v l1.1) (if l2.2 then v l2.1 else -v l2.1)) / 4
