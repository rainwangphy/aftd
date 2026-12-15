import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack
import AFTD.Kb.Tcs.Op3583PackMono

/-!
# op3583_pack_const

Topic: combinatorics   Node: 06cd40f45a99

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

A natural constant has a packing of degree zero with equal code and multiplicity.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_pack_const (x y z : ℝ) (n : ℕ) : op3583_pack x y z 0 0 (n:ℝ) n n := by
  simpa using op3583_pack_mono x y z 0 0 0 n
