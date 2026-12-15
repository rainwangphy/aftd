import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedOrientedNegativeSum
import AFTD.Kb.Tcs.BidirectedModularFlowHasBoundedLift
import AFTD.Kb.Tcs.BidirectedCongruentLiftPosOfLtModSubOne
import AFTD.Kb.Tcs.PrescribedSignedFlowLiftSharpBoundNecessity
import AFTD.Kb.Tcs.PrescribedSignedFlowLiftSharpBoundSufficiency

/-!
# prescribed_signed_flow_lift_sharp_bound_at_connectivity

Topic: graphs   Node: 6cb19cc9de1f

Provenance: original. Related work: AFTD OP-3190 and OP-3234. Chen and Fan, Bidirected trails and integral flows on bidirected graphs, Theorems 1.2–1.3, https://doi.org/10.1016/j.disc.2026.115148. Echeverría and Henderschedt, Appendix A, https://arxiv.org/html/2612.06685v1.

For all natural q≥3, t≥1 and B≥0, the following universal lifting property holds if and only if B≥q−1 and t times max(1,B+1−q) is at least q−1. The property quantifies over all n,m and all bidirected multigraphs on Fin n with edges Fin m, loops and parallel edges allowed. Every nonempty proper vertex cut must have at least t crossing edges. Every prescribed assignment f of integers in 1 through q−1 whose vertex net flows and oriented negative-edge sum are divisible by q admits a zero-divergence integer lift with magnitudes 1 through B inclusive and the same residue as f on every edge. In the formula, natural-number subtraction truncates at zero.
-/

theorem prescribed_signed_flow_lift_sharp_bound_at_connectivity (q t B : ℕ) (hq : 3 ≤ q) (ht : 1 ≤ t) :
    (∀ (n m : ℕ) (src tgt : Fin m → Fin n) (srcOut tgtOut : Fin m → Bool) (f : Fin m → ℤ),
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → t ≤ (bidirected_multigraph_edge_cut src tgt S).card) →
      (∀ e, 1 ≤ f e ∧ f e < (q : ℤ)) →
      (∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) →
      (q : ℤ) ∣ bidirected_oriented_negative_sum srcOut tgtOut f →
      bidirected_modular_flow_has_bounded_lift src tgt srcOut tgtOut q B f) ↔
    q - 1 ≤ B ∧ q - 1 ≤ t * max 1 (B + 1 - q) := by
  exact ⟨prescribed_signed_flow_lift_sharp_bound_necessity q t B hq ht,
    prescribed_signed_flow_lift_sharp_bound_sufficiency q t B hq ht⟩
