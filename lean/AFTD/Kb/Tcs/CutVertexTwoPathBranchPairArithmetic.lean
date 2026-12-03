import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_vertex_two_path_branch_pair_arithmetic

Topic: graphs   Node: 683657be4ebb

Provenance: helper lemma. Arithmetic paired re-hanging kernel toward arXiv:2612.00029, Conjecture 1.

For integers a,b,c,wi,wj with c,wi,wj at least two, at least one of a-b+(wj-1)(c-1) and b-a+(wi-1)(c-1) is strictly positive.
-/

theorem cut_vertex_two_path_branch_pair_arithmetic
    (a b c wi wj : ℤ) (hwi : 2 ≤ wi) (hwj : 2 ≤ wj) (hc : 2 ≤ c) :
    0 < a-b+(wj-1)*(c-1) ∨ 0 < b-a+(wi-1)*(c-1) := by
  have pos : 0 < (wi+wj-2)*(c-1) := by
    apply mul_pos <;> omega
  by_contra! bad
  nlinarith
