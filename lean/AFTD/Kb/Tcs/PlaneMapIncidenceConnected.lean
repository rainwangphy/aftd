import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneMapIncidence
import AFTD.Kb.Tcs.IsRootedPlanePair
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# plane_map_incidence_connected

Topic: graphs   Node: cbf7b8ebafeb

Provenance: helper lemma. OP-4809, check that distance in plane_map_incidence uses a connected graph.

The incidence graph of every valid rooted permutation pair is connected.
-/

theorem plane_map_incidence_connected {d : Multiset ℕ} {p : PlaneMapLabel d.sum}
    (h : is_rooted_plane_pair d p) : (plane_map_incidence p.2.1 p.2.2).Connected := by
  let G := plane_map_incidence p.2.1 p.2.2
  let w : Fin d.sum → PlaneMapVertices p.2.1 p.2.2 := fun i => Sum.inl (Quotient.mk _ i)
  let b : Fin d.sum → PlaneMapVertices p.2.1 p.2.2 := fun i => Sum.inr (Quotient.mk _ i)
  have edge (i) : G.Adj (w i) (b i) :=
    ⟨Sum.inl_ne_inr, Or.inl ⟨i, rfl, rfl⟩⟩
  have cyc (σ : Equiv.Perm (Fin d.sum)) (i : Fin d.sum) :
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ i) = Quotient.mk _ i :=
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  have reach (i) : G.Reachable (w p.1) (w i) := by
    refine h.2.2 (fun j => G.Reachable (w p.1) (w j)) SimpleGraph.Reachable.rfl ?_ ?_ i
    · intro j hj
      have he : w (p.2.1 j) = w j := congrArg Sum.inl (cyc p.2.1 j)
      rwa [he]
    · intro j hj
      have he : b (p.2.2 j) = b j := congrArg Sum.inr (cyc p.2.2 j)
      have hb := (edge (p.2.2 j)).symm.reachable
      rw [he] at hb
      exact (hj.trans (edge j).reachable).trans hb
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨w p.1, ?_⟩
  rintro (u|v)
  · obtain ⟨i,rfl⟩ := Quotient.mk_surjective u
    exact reach i
  · obtain ⟨i,rfl⟩ := Quotient.mk_surjective v
    exact (reach i).trans (edge i).reachable
