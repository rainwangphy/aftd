import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412BranchScan

/-!
# op3412_branch_data

Topic: combinatorics   Node: c1161be14e52

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

Begin the branch scan on all vertices separately for each starting colour, concatenate rank lists, and add the two extension counts.
-/

def op3412_branch_data {n : ℕ} (e : Fin n → Fin n → Bool) (c : Fin n → Bool)
    (k : ℕ) : List ℕ × ℕ :=
  let a := op3412_branch_scan e c k (List.finRange n) false
  let b := op3412_branch_scan e c k (List.finRange n) true
  (a.1 ++ b.1, a.2 + b.2)
