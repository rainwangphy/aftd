import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# bounded_envy_free_two_intervals_one

Topic: fair_division   Node: 3c8465dbbb6f

Provenance: helper lemma. Base case for bounded_envy_free_two_intervals.

One agent admits a bounded protocol with at most two intervals.
-/

theorem bounded_envy_free_two_intervals_one : has_bounded_envy_free_interval_protocol 1 2 := by
  refine ⟨0, RwCakeProtocol.leaf 1 (fun n : ℕ => (n : ℝ)) (fun _ => (0 : Fin 1)), trivial, ?_⟩
  intro μ hμ
  simp only [rw_cake_envy_free_intervals]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro l hl
    have hl0 : l = 0 := by omega
    subst l
    norm_num
  · intro i
    fin_cases i
    simp
  · intro i j
    have hij : i = j := Subsingleton.elim i j
    subst j
    exact le_rfl
