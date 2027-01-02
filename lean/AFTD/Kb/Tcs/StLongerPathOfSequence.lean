import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence

/-!
# st_longer_path_of_sequence

Topic: graphs   Node: ef5cf2bdd8df

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

In a simple graph let P be any walk from x to y. If a sequence of m+1 distinct vertices with m greater than the length of P starts at x, ends at y and has adjacent consecutive terms, there is a simple path from x to y longer than P.
-/

open SimpleGraph SimpleGraph.Walk

namespace STRoute

-- Open version of the walk assembly in simple_graph_cycle_of_injective_sequence.
private theorem assemble {V : Type*} (G : SimpleGraph V) (z : ℕ → V) (m : ℕ)
    (step : ∀ i < m, G.Adj (z i) (z (i+1))) :
    ∃ Q : G.Walk (z 0) (z m), Q.length = m ∧ ∀ i ≤ m, Q.getVert i = z i := by
  induction m generalizing z with
  | zero => exact ⟨.nil, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨Q,hQ,hz⟩ := ih (fun i => z (i+1)) (fun i hi => step (i+1) (by omega))
    refine ⟨.cons (step 0 (by omega)) Q, by simp [hQ], ?_⟩
    rintro (_|i) hi
    · rfl
    · simpa using hz i (by omega)

end STRoute

theorem st_longer_path_of_sequence {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (z : ℕ → V) (m : ℕ) (long : P.length < m)
    (start : z 0 = x) (stop : z m = y)
    (step : ∀ i < m, G.Adj (z i) (z (i+1)))
    (inj : ∀ i j, i < j → j ≤ m → z i ≠ z j) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨W,hW,hz⟩ := STRoute.assemble G z m step
  let Q := W.copy start stop
  have hQ : Q.length = m := by simpa [Q] using hW
  have hget : ∀ i ≤ m, Q.getVert i = z i := by simpa [Q] using hz
  refine ⟨Q, (IsPath.getVert_injOn_iff Q).mp ?_, long.trans_eq hQ.symm⟩
  intro i hi j hj hij
  change i ≤ Q.length at hi
  change j ≤ Q.length at hj
  rw [hQ] at hi hj
  rw [hget i hi,hget j hj] at hij
  rcases lt_trichotomy i j with h|h|h
  · exact (inj i j h hj hij).elim
  · exact h
  · exact (inj j i h hi hij.symm).elim
