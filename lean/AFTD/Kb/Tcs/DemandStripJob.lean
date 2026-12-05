import AFTD.Prelude

/-!
# DemandStripJob

Topic: online_algorithms   Node: 5b3fb16f4bfb

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

A job in online demand strip packing has real duration w with 0 < w and w ≤ 1, and real demand h with 0 < h.
-/

/-- A job in online demand strip packing with real duration w ∈ (0, 1] and positive real demand h. -/
structure DemandStripJob where
  w : ℝ
  h : ℝ
  hw_pos : 0 < w
  hw_le : w ≤ 1
  hh_pos : 0 < h
