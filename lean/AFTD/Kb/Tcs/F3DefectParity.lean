import AFTD.Prelude
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3DefectDegree

/-!
# f3_defect_parity

Topic: combinatorics   Node: e5b5da8d050f

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For x in S there is a natural d with f3_defect S x + 2d + 1 = |S|.
-/

theorem f3_defect_parity {n : ℕ} {S : Finset (Fin n → ZMod 3)} {x : Fin n → ZMod 3}
    (hx : x ∈ S) : ∃ d : ℕ, f3_defect S x + 2*d + 1 = S.card := by
  exact ⟨_, f3_defect_degree hx⟩
