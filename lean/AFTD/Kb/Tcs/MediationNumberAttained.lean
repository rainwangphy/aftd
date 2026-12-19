import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsLoopless
import AFTD.Kb.Tcs.DigraphIsMediated
import AFTD.Kb.Tcs.DigraphMaxInDegree
import AFTD.Kb.Tcs.MediationNumber
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mediation_number_attained

Topic: combinatorics   Node: 4332278b3917

Provenance: helper lemma. arXiv:2612.28217, Definition 2.1

For every natural number n, there exists a directed graph D : Digraph (Fin n) that is loopless and mediated whose maximum in-degree equals the mediation number μ(n).
-/

/-- The mediation number μ(n) is attained by some loopless mediated digraph on Fin n. -/
theorem mediation_number_attained (n : ℕ) : ∃ D : Digraph (Fin n), digraph_is_loopless D ∧ digraph_is_mediated D ∧ digraph_max_in_degree D = mediation_number n := by
  let D0 : Digraph (Fin n) := ⟨fun u v => u < v⟩
  have hloop : digraph_is_loopless D0 := fun v => lt_irrefl v
  have hmed : digraph_is_mediated D0 := by
    intro u v hne
    rcases lt_or_gt_of_ne hne with h | h
    · left; exact h
    · right; left; exact h
  have hne : {k | ∃ D : Digraph (Fin n), digraph_is_loopless D ∧ digraph_is_mediated D ∧ digraph_max_in_degree D = k}.Nonempty :=
    ⟨digraph_max_in_degree D0, D0, hloop, hmed, rfl⟩
  exact Nat.sInf_mem hne
