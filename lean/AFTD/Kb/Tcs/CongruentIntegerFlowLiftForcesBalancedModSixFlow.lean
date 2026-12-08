import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSumVertices

/-!
# congruent_integer_flow_lift_forces_balanced_mod_six_flow

Topic: graphs   Node: c255452acb78

Provenance: helper lemma. Necessity of the balance hypothesis in OP-3190; the parity fact behind Claim 16 of the appendix of arXiv:2612.06685 (Every flow-admissible signed graph has a nowhere-zero 8-flow).

A bidirected (signed) multigraph with loops and parallel edges allowed is given by a vertex type V, an edge type E, maps src tgt : E → V naming the two ends of each edge (a loop has src e = tgt e) and Boolean maps srcOut tgtOut : E → Bool, true when that end is directed away from its vertex; an edge e is negative exactly when srcOut e = tgtOut e and positive otherwise. If φ : E → ℤ is an integer flow (bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0 at every vertex v) and f : E → ℤ satisfies 6 ∣ φ e − f e for every edge e, then the number of negative edges e (srcOut e = tgtOut e) with f e odd is even. So the balance hypothesis is necessary for a congruent integer lift.
-/

theorem congruent_integer_flow_lift_forces_balanced_mod_six_flow {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f φ : E → ℤ)
    (hφ : ∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0)
    (hcong : ∀ e, (6 : ℤ) ∣ φ e - f e) :
    Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card := by
  have hsum := bidirected_multigraph_net_flow_sum_vertices src tgt srcOut tgtOut φ
  rw [Finset.sum_eq_zero (fun v _ => hφ v)] at hsum
  have h2 : (∑ e : E, (if srcOut e = tgtOut e then φ e else 0)) % 2 = 0 := by
    have key : ∀ e : E, ∃ k : ℤ, ((if srcOut e then φ e else -φ e) + (if tgtOut e then φ e else -φ e))
        = 2 * ((if srcOut e = tgtOut e then φ e else 0) + 2 * k) := by
      intro e
      cases srcOut e <;> cases tgtOut e <;> simp
      · exact ⟨-φ e, by ring⟩
      · exact ⟨0, by ring⟩
    choose k hk using key
    rw [Finset.sum_congr rfl (fun e _ => hk e), ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum
    omega
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter]
  have h3 : ((∑ e : E, (if srcOut e = tgtOut e then φ e else 0) : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  rw [← h3]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨c, hc⟩ := hcong e
  by_cases hn : srcOut e = tgtOut e
  · by_cases ho : Odd (f e)
    · have : Odd (φ e) := by
        obtain ⟨m, hm⟩ := ho; exact ⟨m + 3 * c, by omega⟩
      simp [hn, ho, (ZMod.intCast_eq_one_iff_odd).2 this]
    · have he : Even (φ e) := by
        obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1 ho; exact ⟨m + 3 * c, by omega⟩
      simp [hn, ho, (ZMod.intCast_eq_zero_iff_even).2 he]
  · simp [hn]
