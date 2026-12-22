import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.CakeHalfPoint
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# bounded_envy_free_two_intervals_two

Topic: fair_division   Node: 5a696c2bcf36

Provenance: helper lemma. Cut and choose; checks that the query model is usable

For two agents there is a bounded deterministic Robertson-Webb protocol that always ends in a complete envy-free allocation with at most two intervals per agent. Two queries suffice: agent 0 halves the cake and agent 1 chooses.
-/

theorem bounded_envy_free_two_intervals_two : has_bounded_envy_free_interval_protocol 2 2 := by
  classical
  let lf : ℝ → Fin 2 → RwCakeProtocol 2 := fun y a =>
    .leaf 2 (fun l => if l = 0 then 0 else if l = 1 then y else 1) (fun l => if l = 0 then a else 1 - a)
  refine ⟨2, .cut 0 0 (1/2) fun o => match o with
    | none => lf 0 0
    | some y => .eval 1 0 y fun r => if 1/2 ≤ r then lf y 1 else lf y 0, ?_, ?_⟩
  · intro o
    cases o with
    | none => trivial
    | some y => intro r; dsimp only; split <;> trivial
  · intro μ hμ
    have split : ∀ i y, 0 ≤ y → y ≤ 1 → (μ i).real (Set.Icc 0 y) + (μ i).real (Set.Icc y 1) = 1 := by
      intro i y h0 h1
      obtain ⟨h, h', h''⟩ := hμ i
      have e : (μ i).real (Set.Icc y 1) = (μ i).real (Set.Ioc y 1) := by
        simp only [MeasureTheory.Measure.real]; rw [MeasureTheory.measure_congr (MeasureTheory.Ioc_ae_eq_Icc (μ := μ i))]
      rw [e, ← MeasureTheory.measureReal_union (by rw [Set.disjoint_left]; intro z hz hz'; simp at *; linarith) measurableSet_Ioc,
        Set.Icc_union_Ioc_eq_Icc h0 h1]
      simp [MeasureTheory.Measure.real, h'']
    refine ⟨fun y h0 h1 hy => ?_, fun hno => ?_⟩
    · have s0 := split 0 y h0 h1
      have s1 := split 1 y h0 h1
      rw [hy] at s0
      change rw_cake_envy_free_intervals 2 μ (if 1/2 ≤ (μ 1).real (Set.Icc 0 y) then lf y 1 else lf y 0)
      split
      · rename_i hr
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · intro l hl; interval_cases l <;> simp [h0, h1]
        · intro i; exact (Finset.card_le_univ _).trans (by simp)
        · intro i j; fin_cases i <;> fin_cases j <;> simp [cake_piece_value, Fin.sum_univ_two] <;> linarith
      · rename_i hr
        push Not at hr
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · intro l hl; interval_cases l <;> simp [h0, h1]
        · intro i; exact (Finset.card_le_univ _).trans (by simp)
        · intro i j; fin_cases i <;> fin_cases j <;> simp [cake_piece_value, Fin.sum_univ_two] <;> linarith
    · obtain ⟨h, h', h''⟩ := hμ 0
      obtain ⟨y, h0, h1, hy⟩ := cake_half_point (μ 0) h''
      exact absurd hy (hno y h0 h1)
