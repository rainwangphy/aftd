import AFTD.Prelude
import AFTD.Kb.Tcs.SecretaryQ

/-!
# secretary_q_three_one

Topic: online_algorithms   Node: 2fbd6d1211c7

Provenance: helper lemma. arXiv:2612.13514 Definition 23

In the secretary problem with 3 candidates, the threshold policy with threshold 1 succeeds with probability 1/2, so secretary_q 3 1 = 1 / 2.
-/

open scoped BigOperators Classical in
/-- q_3(1) = 1/2 in the 3-candidate secretary problem. -/
lemma secretary_q_three_one : secretary_q 3 1 = 1 / 2 := by
  unfold secretary_q
  have h : Finset.Icc (1 + 1) 3 = {2, 3} := rfl
  rw [h]
  norm_num
