import AFTD.Prelude

/-!
# per_height_cert_k

Topic: online_algorithms   Node: 454d0211d496

Provenance: formalization of a published result. Source: arXiv:2612.35875, Section 5.4, equation (5.4)

The certificate ratio bound function K(q) = (1 + 1/q) / (1 - q).
-/

/-- The certificate ratio bound function K(q) = (1 + 1/q) / (1 - q). -/
noncomputable def per_height_cert_k (q : ℝ) : ℝ :=
  (1 + 1 / q) / (1 - q)
