import AFTD.Prelude

/-!
# ExpressListConfig

Topic: data_structures   Node: e39560034d2c

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

An ExpressList configuration consists of a number of stations m ≥ 2 and a gap list g assigning each station index j : Fin m an integer gap g_j ≥ 2.
-/

/-- An ExpressList configuration with m ≥ 2 stations and gap list g where each gap is at least 2. -/
structure ExpressListConfig where
  m : ℕ
  hm : 2 ≤ m
  g : Fin m → ℕ
  hg : ∀ j : Fin m, 2 ≤ g j
