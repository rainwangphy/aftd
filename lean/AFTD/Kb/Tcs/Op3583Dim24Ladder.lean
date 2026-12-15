import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularLadder
import AFTD.Kb.Tcs.Op3583Dim24Nonneg
import AFTD.Kb.Tcs.Op3583Dim24Step
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583Dim24Sequence

/-!
# op3583_dim24_ladder

Topic: combinatorics   Node: a6e9771b078e

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

In dimension 24 the explicit sequence gives an angular ladder of order eleven for D equal to 196560.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_ladder : op3583_angular_ladder 24 11 196560 := by
  let c : ℕ → ℝ := fun i => if i = 0 then 196560 else if i = 1 then (-2378376) else if i = 2 then (64096032/5) else if i = 3 then (-203219016/5) else if i = 4 then (252796544/3) else if i = 5 then (-120015168) else if i = 6 then (1798171648/15) else if i = 7 then (-1260232064/15) else if i = 8 then (121511936/3) else if i = 9 then (-38391808/3) else if i = 10 then (11927552/5) else if i = 11 then (-2981888/15) else 0
  refine ⟨op3583_dim24_sequence,c,?_,?_,?_,op3583_dim24_nonneg,?_⟩
  · intro u
    norm_num [op3583_dim24_sequence,c,sum_range_succ,smul_eq_mul]
    ring
  · norm_num [op3583_dim24_sequence,smul_eq_mul]
  · intro k hk z A hA
    push_cast
    exact op3583_dim24_step k hk z A hA
  · norm_num [op3583_dim24_sequence,smul_eq_mul,prod_range_succ]
