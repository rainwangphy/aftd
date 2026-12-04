import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# grounded_laplacian_zero_solution

Topic: graphs   Node: 696babde4595

Provenance: helper lemma. Grounded Dirichlet uniqueness for random-walk hitting times in OP-2435, arXiv:2611.34295.

On a finite connected simple graph, if a rational-valued function vanishes at a chosen root and has zero graph Laplacian at every other vertex, then it vanishes everywhere.
-/

open Finset Matrix

theorem grounded_laplacian_zero_solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : V) (h : V → ℚ)
    (hc : G.Connected) (ht : h t = 0)
    (hrec : ∀ u, u ≠ t → (G.degree u : ℚ)*h u -
      ∑ v ∈ G.neighborFinset u, h v = 0) : ∀ u, h u = 0 := by
  have henergy : Matrix.toLinearMap₂' ℚ (G.lapMatrix ℚ) h h = 0 := by
    rw [Matrix.toLinearMap₂'_apply', dotProduct]
    apply Finset.sum_eq_zero
    intro u hu
    by_cases hut : u = t
    · subst u
      simp [ht]
    · rw [G.lapMatrix_mulVec_apply, hrec u hut]
      ring
  have hadj : ∀ u v : V, G.Adj u v → h u = h v :=
    (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj ℚ h).mp henergy
  have hreach : ∀ u v : V, G.Reachable u v → h u = h v := by
    intro u v hr
    rcases hr with ⟨w⟩
    induction w with
    | nil => rfl
    | cons he w ih => exact (hadj _ _ he).trans ih
  intro u
  exact (hreach u t (hc u t)).trans ht
