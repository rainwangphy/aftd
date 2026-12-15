import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack

/-!
# op3583_pack_mono

Topic: combinatorics   Node: c9706bc71664

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

A natural multiple of a monomial has the indicated packing, with that natural number as multiplicity.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_pack_mono (x y z : ℝ) (a b c n : ℕ) :
    op3583_pack x y z a b (n * (x^a*y^b*z^c)) (n*((2:ℕ)^160)^(a+8*b+320*c)) n := by
  refine ⟨Fin n,inferInstance,fun _ => a,fun _ => b,fun _ => c,
    fun _ => le_rfl,fun _ => le_rfl,?_⟩
  simp
