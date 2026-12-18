import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoTracksInside
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op3440_component_fork_obstruction

Topic: graphs   Node: f2440d71b789

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2, session 9. First use the tour layout of the original colors to see that some edge of the component changes color. If each endpoint has only the other as neighbor, the component is a subset of those two tracks. Use op3440_two_tracks_inside.

If a component of a graph on the tracks does not lie on any simple circuit, it contains two edges sharing a track, with at least one of these edges joining tracks of different original colors.
-/

open OP3440.Cord OP3440.Trace in
theorem op3440_component_fork_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (h : Orders s) (F : SimpleGraph (Bool × V)) (a : Bool × V)
    (bad : ¬inside (stars s) {b | F.Reachable a b}) :
    ∃ x y z : Bool × V, F.Reachable a x ∧ F.Adj x y ∧ F.Adj x z ∧
      x.1 ≠ y.1 ∧ y ≠ z := by
  classical
  by_contra h_none
  have h_none' : ∀ x y z, F.Reachable a x → F.Adj x y → F.Adj x z → x.1 ≠ y.1 → y = z := by
    intro x y z hx hxy hxz hcol
    by_contra hne
    exact h_none ⟨x, y, z, hx, hxy, hxz, hcol, hne⟩
  by_cases h_cross : ∃ u v, F.Reachable a u ∧ F.Adj u v ∧ u.1 ≠ v.1
  · rcases h_cross with ⟨u, v, h_au, h_uv, h_col⟩
    have h_av : F.Reachable a v := h_au.trans ⟨SimpleGraph.Walk.cons h_uv SimpleGraph.Walk.nil⟩
    have h_vu : F.Adj v u := F.adj_symm h_uv
    have hu_only : ∀ z, F.Adj u z → z = v := fun z hz =>
      (h_none' u v z h_au h_uv hz h_col).symm
    have hv_only : ∀ z, F.Adj v z → z = u := fun z hz =>
      (h_none' v u z h_av h_vu hz (Ne.symm h_col)).symm
    have step_mem : ∀ x y, (x = u ∨ x = v) → F.Adj x y → (y = u ∨ y = v) := by
      intro x y hx hadj
      rcases hx with rfl | rfl
      · right; exact hu_only y hadj
      · left; exact hv_only y hadj
    have walk_mem : ∀ x y, F.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) := by
      intro x y p
      induction p with
      | nil => intro hx; exact hx
      | @cons x' z y' hadj p' ih =>
        intro hx'
        have hz := step_mem x' z hx' hadj
        exact ih hz
    have h_sub : {b | F.Reachable a b} ⊆ {u, v} := by
      intro b hb
      have hub : F.Reachable u b := h_au.symm.trans hb
      rcases hub with ⟨p⟩
      have := walk_mem u b p (Or.inl rfl)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact this
    have h_in : inside (stars s) {u, v} := op3440_two_tracks_inside s h u v
    exact bad (op3440_two_tracks_inside_inside_mono (stars s) h_sub h_in)
  · have h_cross' : ∀ u v, F.Reachable a u → F.Adj u v → u.1 = v.1 := by
      intro u v hu hadj
      by_contra hne
      exact h_cross ⟨u, v, hu, hadj, hne⟩
    have same_color : ∀ b, F.Reachable a b → b.1 = a.1 := by
      have key : ∀ {u v : Bool × V}, F.Walk u v → F.Reachable a u → v.1 = u.1 := by
        intro u v p
        induction p with
        | nil => intro _; rfl
        | @cons x y z hadj p' ih =>
          intro hu
          have hy : F.Reachable a y := hu.trans ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
          have hxy : x.1 = y.1 := h_cross' x y hu hadj
          have hzy : z.1 = y.1 := ih hy
          rw [hzy, ← hxy]
      intro b hb
      rcases hb with ⟨w⟩
      exact key w (SimpleGraph.Reachable.refl a)
    have h_sub : {b | F.Reachable a b} ⊆ {e | e.1 = a.1} := by
      intro b hb
      exact same_color b hb
    have h_in : inside (stars s) {e | e.1 = a.1} :=
      op3440_two_tracks_inside_color_cycle s h a.1 a.2
    exact bad (op3440_two_tracks_inside_inside_mono (stars s) h_sub h_in)
