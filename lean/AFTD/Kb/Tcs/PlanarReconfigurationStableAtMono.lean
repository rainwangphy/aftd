import AFTD.Prelude
import AFTD.Kb.Tcs.PlanarReconfigurationStableAt
import AFTD.Kb.Tcs.SimpleGraphIsPlanar

/-!
# planar_reconfiguration_stable_at_mono

Topic: graphs   Node: 92feaf265d2d

Provenance: helper lemma. arXiv:2612.41364 Sec. 1

If K is a stability threshold bound for the class of finite simple planar graphs of maximum degree at most Δ, then every K' ≥ K is also a stability threshold bound for that class.
-/

/-- Monotonicity of stability bounds: any K' ≥ K is also a stability bound for planar graphs of maximum degree at most Δ. -/
theorem planar_reconfiguration_stable_at_mono {Δ K K' : ℕ} (h : K ≤ K')
    (hst : planar_reconfiguration_stable_at Δ K) :
    planar_reconfiguration_stable_at Δ K' := by
  intro V _ _ G _ hplanar hdeg k hk
  exact hst V G hplanar hdeg k (h.trans hk)
