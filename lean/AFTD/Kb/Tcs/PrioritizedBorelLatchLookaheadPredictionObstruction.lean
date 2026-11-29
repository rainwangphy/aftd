import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385LatchLookaheadGame
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prioritized_borel_latch_lookahead_prediction_obstruction

Topic: automata   Node: 5ceed13d0d5c

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. A four-state separation example for OP-1385, experiment 44458.

For any next-state predictor based on current public node, current state and direction, the four-state example has a legal play on which every prediction fails.
-/

theorem prioritized_borel_latch_lookahead_prediction_obstruction
    (owner : List Bool × (Bool × Bool) → BorelGamePlayer) (W : Fin 3 → Set (ℕ → Bool))
    (hW : ∀ p, MeasurableSet (W p)) (P : List Bool → (Bool × Bool) → Bool → (Bool × Bool)) :
    let G := op1385LatchLookaheadGame owner W hW
    ∃ π : ℕ → TreeGameEdge (Bool × Bool) 3, (∀ n, π n ∈ G.edges) ∧
      ((π 0).source_node = [] ∧ (π 0).source_state = G.init_state) ∧
      (∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
        (π (n+1)).source_state = (π n).target_state) ∧
      (∀ n, (π n).target_state ≠ P (π n).source_node (π n).source_state (π n).dir) := by
  let z : ℕ → List Bool × Bool := Nat.rec ([],false) (fun _ z =>
    (z.1 ++ [z.2], !(P z.1 (false,z.2) z.2).2))
  let π (n : ℕ) : TreeGameEdge (Bool × Bool) 3 :=
    ⟨(z n).1,(false,(z n).2),(z n).2,0,(false,(z (n+1)).2)⟩
  refine ⟨π,fun _ => ⟨le_rfl,rfl⟩,⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro n h
  have hh := congrArg Prod.snd h
  change (!(P (z n).1 (false,(z n).2) (z n).2).2) = (P (z n).1 (false,(z n).2) (z n).2).2 at hh
  cases hbit : (P (z n).1 (false,(z n).2) (z n).2).2 <;> simp [hbit] at hh
