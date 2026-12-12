import AFTD.Prelude

/-!
# sdp_literal_value

Topic: approximation   Node: bf616072e6bb

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, equation (1) and Appendix A.1 (sdpLitY, with litVec unfolded and Mathlib's dotProduct for dot)

With n d : ℕ implicit, takes in this order v0 : Fin d → ℝ, v : Fin n → Fin d → ℝ and a literal l : Fin n × Bool, and returns the real number (1 + dotProduct v0 w) / 2, where w is the literal's vector: w = v l.1 if l.2 = true and w = -(v l.1) if l.2 = false. No hypothesis on the vectors is part of the definition.
-/

noncomputable def sdp_literal_value {n d : ℕ} (v0 : Fin d → ℝ) (v : Fin n → Fin d → ℝ) (l : Fin n × Bool) : ℝ :=
  (1 + dotProduct v0 (if l.2 then v l.1 else -v l.1)) / 2
