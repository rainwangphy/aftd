import AFTD.Prelude

/-!
# two_arm_offset

Topic: graphs   Node: 73d1c70df35d

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The forward distance on the cycle from the base vertex s to v, i.e. the index (v - s) in Fin n, measuring position along the cyclic order starting at s.
-/

/-- Cyclic offset of v from s in Fin n: (v - s).val, an index in [0, n). -/
def two_arm_offset (n : ℕ) [NeZero n] (s v : Fin n) : ℕ := (v - s).val
