import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTwoStationaryGuardsObstruction
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_hole_continuous_confinement_obstruction

Topic: graphs   Node: c383414e77f4

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

A 14-vertex graph without an induced six-vertex path has an induced six-cycle and a deep robber. No sequence of legal three-cop moves that continuously covers every neighbor of the stationary robber can bring a cop within capture distance. Three unrestricted cops win from the same placement.
-/

/-- Placements reachable along a finite sequence of joint moves, with every
neighbor of the stationary robber covered after each move. -/
inductive op606ConfinedReach {V : Type*} (G : SimpleGraph V) {c : ℕ}
    (r : V) (start : Fin c → V) : (Fin c → V) → Prop where
  | start : op606ConfinedReach G r start start
  | step {C C' : Fin c → V} (prev : op606ConfinedReach G r start C)
      (legal : ∀ i, C' i = C i ∨ G.Adj (C i) (C' i))
      (guard : ∀ z, G.Adj r z → ∃ i, C' i=z ∨ G.Adj (C' i) z) :
      op606ConfinedReach G r start C'

theorem pk_free_hole_continuous_confinement_obstruction :
    ∃ (G : SimpleGraph (Fin 14)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r : Fin 14),
      (∀ j, r ≠ f j ∧ ¬G.Adj r (f j)) ∧
      (∀ z, G.Adj r z → ∃ i : Fin 3, G.Adj ((![f 3,f 4,f 5] : Fin 3 → Fin 14) i) z) ∧
      (∀ C, op606ConfinedReach G r ![f 3,f 4,f 5] C → ∀ i, C i ≠ r ∧ ¬G.Adj (C i) r) ∧
      CopsCanWinFrom G 3 ![f 3,f 4,f 5] r := by
  classical
  let G := Op606Mobile.graph
  let r : Fin 14 := 12
  let C₀ := Op606Mobile.initial
  have next_small : ∀ (u : Fin 14), u.val < 6 → ∀ v, v=u ∨ G.Adj u v → v.val < 12 := by
    change ∀ u : Fin 14, u.val < 6 → ∀ v, v=u ∨ Op606Mobile.graph.Adj u v → v.val < 12
    decide
  have covering : ∀ a b c : Fin 14, a.val<12 → b.val<12 → c.val<12 →
      (∀ z : Fin 14, Op606Mobile.graph.Adj 12 z →
        (a=z ∨ Op606Mobile.graph.Adj a z) ∨ (b=z ∨ Op606Mobile.graph.Adj b z) ∨ (c=z ∨ Op606Mobile.graph.Adj c z)) →
      a.val<6 ∧ b.val<6 ∧ c.val<6 := by decide
  have invariant (C) (hc : op606ConfinedReach G r C₀ C) : ∀ i, (C i).val < 6 := by
    induction hc with
    | start => exact (by decide : ∀ i, (Op606Mobile.initial i).val < 6)
    | @step C C' history legal guard ih =>
      have h (i) := next_small (C i) (ih i) (C' i) (legal i)
      have result := covering (C' 0) (C' 1) (C' 2) (h 0) (h 1) (h 2) (by
        intro z hz
        obtain ⟨i,hi⟩ := guard z hz
        fin_cases i
        · exact .inl hi
        · exact .inr (.inl hi)
        · exact .inr (.inr hi))
      intro j
      fin_cases j
      · exact result.1
      · exact result.2.1
      · exact result.2.2
  refine ⟨G,Op606Mobile.connected,Op606Mobile.no_path,Op606Mobile.hole,r,?_,?_,?_,Op606Mobile.three⟩
  · exact (by decide : ∀ i, (12 : Fin 14) ≠ Op606Mobile.near i ∧ ¬ Op606Mobile.graph.Adj 12 (Op606Mobile.near i))
  · exact (by decide : ∀ z, Op606Mobile.graph.Adj 12 z → ∃ i, Op606Mobile.graph.Adj (Op606Mobile.initial i) z)
  · have far : ∀ u : Fin 14, u.val < 6 → u ≠ 12 ∧ ¬Op606Mobile.graph.Adj u 12 := by decide
    exact fun C h i => far _ (invariant C h i)
