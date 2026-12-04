import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeBridgeCut
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_bridge_commute_time

Topic: graphs   Node: 4dd0ed104607

Provenance: helper lemma. Bridge-cut identity for the random-walk hitting-time route toward OP-2435, arXiv:2611.34295.

If uv is the only edge across a cut in a connected finite graph with m edges, the sum of the expected hitting times from u to v and v to u is 2m.
-/

theorem simple_walk_bridge_commute_time {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V)
    (hc : G.Connected) (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (hcut : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = u ∧ y = v) :
    simple_walk_mean_hit G u v + simple_walk_mean_hit G v u = 2*(G.edgeFinset.card : ℚ) := by
  have hcut' : ∀ x ∈ Sᶜ, ∀ y ∉ Sᶜ, G.Adj x y → x = v ∧ y = u := by
    intro x hx y hy hxy
    have hx' : x ∉ S := Finset.mem_compl.mp hx
    have hy' : y ∈ S := by simpa using hy
    obtain ⟨hyu, hxv⟩ := hcut y hy' x hx' hxy.symm
    exact ⟨hxv,hyu⟩
  have h1 := simple_walk_hitting_time_bridge_cut G S u v hc hu hv huv hcut
  have h2 := simple_walk_hitting_time_bridge_cut G Sᶜ v u hc (Finset.mem_compl.mpr hv)
    (by simpa using hu) huv.symm hcut'
  rw [h1,h2, Finset.sum_add_sum_compl]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges
