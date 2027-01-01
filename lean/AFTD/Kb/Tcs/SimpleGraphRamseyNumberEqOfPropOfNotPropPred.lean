import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.Op2378NatSInfEqOfMemOfLe

/-!
# simple_graph_ramsey_number_eq_of_prop_of_not_prop_pred

Topic: combinatorics   Node: 233ce4d382fc

Provenance: helper lemma. folklore

If the two-color Ramsey property holds on N vertices for N > 0 and fails on N - 1 vertices, then the Ramsey number equals N.
-/

/-- If the two-color Ramsey property holds on N vertices for N > 0 and fails on N - 1 vertices, then the Ramsey number equals N. -/
theorem simple_graph_ramsey_number_eq_of_prop_of_not_prop_pred {α β : Type*}
    (F : SimpleGraph α) (H : SimpleGraph β) (N : ℕ) (hN : 0 < N)
    (hprop : simple_graph_ramsey_property F H N)
    (hnot : ¬ simple_graph_ramsey_property F H (N - 1)) :
    simple_graph_ramsey_number F H = N := by
  unfold simple_graph_ramsey_number
  apply op_2378_nat_sInf_eq_of_mem_of_le
  · exact ⟨hN, hprop⟩
  · intro n hn
    rcases hn with ⟨-, hn_prop⟩
    by_contra! hlt
    have hle : n ≤ N - 1 := Nat.le_pred_of_lt hlt
    have : simple_graph_ramsey_property F H (N - 1) := simple_graph_ramsey_property_mono F H hle hn_prop
    exact hnot this
