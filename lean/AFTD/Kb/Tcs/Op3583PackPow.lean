import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack
import AFTD.Kb.Tcs.Op3583PackConst
import AFTD.Kb.Tcs.Op3583PackMul

/-!
# op3583_pack_pow

Topic: combinatorics   Node: 91984d0db19a

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

Taking a natural power multiplies the degree bounds and raises the packed code, value and multiplicity to that power.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_pack_pow {x y z v : ℝ} {a b p m : ℕ}
    (h : op3583_pack x y z a b v p m) (k : ℕ) :
    op3583_pack x y z (a*k) (b*k) (v^k) (p^k) (m^k) := by
  induction k with
  | zero => simpa using op3583_pack_const x y z 1
  | succ k ih =>
    rw [mul_add,mul_add,mul_one,mul_one,pow_succ,pow_succ,pow_succ]
    exact op3583_pack_mul ih h
