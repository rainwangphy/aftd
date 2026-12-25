import AFTD.Prelude

/-!
# cycle_power_class

Topic: graphs   Node: d3a85949d3e6

Provenance: helper lemma. step towards rainbow_indep_diagonal_max_degree

For s ≥ 1 and n ≥ 1 the r-th cyclic residue class mod s is the set {r + i*s : i < n} of vertices of ZMod (s*n).
-/

/-- The r-th residue class modulo s inside ZMod (s * n): {r + i * s : i < n}. -/
def cycle_power_class (s n r : ℕ) : Finset (ZMod (s * n)) := (Finset.range n).image (fun i => ((r + i * s : ℕ) : ZMod (s * n)))
