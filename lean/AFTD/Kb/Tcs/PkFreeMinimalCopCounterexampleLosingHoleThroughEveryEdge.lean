import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleAntineighborhoodPreconnected
import AFTD.Kb.Tcs.CopWinOfCollapsingDominatedRobberRegion
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy

/-!
# pk_free_minimal_cop_counterexample_losing_hole_through_every_edge

Topic: graphs   Node: c1a7c243ab3c

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

In an induced-subgraph-minimal counterexample, every oriented edge starts a chasing train that yields an induced k-cycle with that edge at its prescribed far end. The middle vertex of the three unoccupied cycle sites is a losing robber position for the aligned k minus three cops.
-/

theorem pk_free_minimal_cop_counterexample_losing_hole_through_every_edge {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (lose : ¬HasCopWinStrategy G (k-3))
    (minimal : ∀ T : Set V, T≠Set.univ → (G.induce T).Connected → HasCopWinStrategy (G.induce T) (k-3))
    (v b : V) (vb : G.Adj v b) :
    ∃ (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k), s.val=1 ∧ (∃ i : Fin k, i.val+1=k ∧ f i=v) ∧
      (∃ i : Fin k, i.val+2=k ∧ f i=b) ∧
      ∃ C : Fin (k-3) → V, Op606Canonical.aligned f C ∧ ¬CopsCanWinFrom G (k-3) C (f s) := by
  classical
  have contact : ∃ x, ¬Op606Region.covers G v x ∧ G.Adj b x := by
    by_contra! none
    let D : Set V := {b}
    have nv : v∉D := vb.ne
    have red := cop_win_of_collapsing_dominated_robber_region G hc (by omega : 2≤k-3) D v nv
      (fun x hx z e _ => by
        have eq : x=b := hx
        by_contra no
        exact none z no (eq ▸ e))
      ⟨b,fun x hx => .inl (show x=b from hx).symm⟩
    have proper : Dᶜ≠Set.univ := by
      intro eq
      have : b∈Dᶜ := eq ▸ Set.mem_univ b
      exact this rfl
    exact lose (red.2 (minimal Dᶜ proper red.1))
  by_contra! none
  exact lose (pk_free_cop_win_of_middle_hole_states_through_edge G hk hp v b vb
    (pk_free_minimal_cop_counterexample_antineighborhood_preconnected G hc hk hp lose minimal v) contact none)
