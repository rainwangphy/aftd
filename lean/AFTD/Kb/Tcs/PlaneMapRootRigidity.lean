import AFTD.Prelude
import AFTD.Kb.Tcs.IsRootedPlanePair
import AFTD.Kb.Tcs.PlaneMapIncidence

/-!
# plane_map_root_rigidity

Topic: graphs   Node: ad3754557dd8

Provenance: helper lemma. OP-4809, uniform sampling check for plane_map_diameter_tail.

For any label satisfying is_rooted_plane_pair, a permutation fixing its root and commuting with both rotations equals the identity.
-/

theorem plane_map_root_rigidity {d : Multiset ℕ} {p : PlaneMapLabel d.sum}
    (h : is_rooted_plane_pair d p) (π : Equiv.Perm (Fin d.sum)) (hr : π p.1 = p.1)
    (hs : Function.Commute π p.2.1) (ht : Function.Commute π p.2.2) : π = 1 := by
  apply Equiv.ext
  intro i
  exact h.2.2 (fun j => π j = j) hr
    (fun j hj => (hs j).trans (congrArg p.2.1 hj))
    (fun j hj => (ht j).trans (congrArg p.2.2 hj)) i
