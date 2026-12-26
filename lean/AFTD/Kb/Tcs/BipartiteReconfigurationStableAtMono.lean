import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteReconfigurationStableAt

/-!
# bipartite_reconfiguration_stable_at_mono

Topic: graphs   Node: 6139f55006f4

Provenance: helper lemma. arXiv:2612.41364, Section 1

If K is a stability threshold bound for the class of finite simple bipartite graphs of maximum degree at most Δ, then every K' ≥ K is also a stability threshold bound for that class.
-/

/-- Monotonicity of the stability bound property: if K is a valid stability bound for bipartite graphs of maximum degree at most Δ, then any K' ≥ K is also a valid stability bound. -/
lemma bipartite_reconfiguration_stable_at_mono {Δ K K' : ℕ} (h : K ≤ K')
    (hst : bipartite_reconfiguration_stable_at Δ K) :
    bipartite_reconfiguration_stable_at Δ K' := by
  intro V _ _ G _ hG hΔ k hk
  exact hst V G hG hΔ k (le_trans h hk)
