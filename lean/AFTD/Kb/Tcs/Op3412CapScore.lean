import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412BranchData

/-!
# op3412_cap_score

Topic: combinatorics   Node: d0a543c26061

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

For k-vertex paths, sum the positive parts of n minus k minus twice the total branch rank and also return the number of paths on k+1 vertices.
-/

def op3412_cap_score {n : ℕ} (e : Fin n → Fin n → Bool) (c : Fin n → Bool)
    (k : ℕ) : ℕ × ℕ :=
  let v := op3412_branch_data e c k
  ((v.1.map (fun r => n - k - 2 * r)).sum, v.2)
