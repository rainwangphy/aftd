import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSharpTaggedIntervalDensity
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_sharp_tagged_witness_lag

Topic: combinatorics   Node: b476af645d18

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5, 7 and 9. The finite sign-walk and area witness are from the paper. These structural statements concern the internal matching route.

A witness window with K descents left by shallow matching has lag at most 14 plus 5K.
-/

theorem recaman_sharp_tagged_witness_lag {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t) :
    t.val-s.val ≤ 14+5*ShallowFrontier.vacancies u s.val (t.val-s.val) := by
  have st : s.val < t.val := w.1
  have e : s.val+(t.val-s.val)=t.val := by omega
  have h := recaman_sharp_tagged_interval_density u hu s.val (t.val-s.val) (by have := t.isLt; omega)
  rw [e] at h
  simp only [ShallowFrontier.H, ShallowFrontier.point_cast,ShallowFrontier.point_index,w.2.1] at h
  omega
