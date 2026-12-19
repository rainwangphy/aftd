import AFTD.Prelude
import AFTD.Kb.Tcs.PrescribedSignedFlowLiftSharpBoundSufficiency
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedModularFlowHasBoundedLift
import AFTD.Kb.Tcs.BidirectedOrientedNegativeSum
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# prescribed_signed_flow_lift_on_finite_types

Topic: graphs   Node: 58203569e2f2

Provenance: helper lemma. Transfer lemmas for the prescribed congruent eight-flow lift, arXiv:2612.06685, Appendix A. Uses the sufficient lifting bound from OP-3300.

For arbitrary finite vertex and edge types, the sharp sufficient bound B ≥ q−1 and t max(1,B+1−q) ≥ q−1 gives a congruent lift of magnitude at most B for every prescribed nonzero residue assignment with q dividing all vertex divergences and the oriented negative-edge sum on a t-edge-connected bidirected multigraph, for q ≥ 3 and t ≥ 1.
-/

open Finset in
theorem prescribed_signed_flow_lift_on_finite_types {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] (q t B : ℕ) (hq : 3 ≤ q) (ht : 1 ≤ t)
    (bound : q-1 ≤ B ∧ q-1 ≤ t * max 1 (B+1-q))
    (s d : E → V) (u w : E → Bool) (r : E → ℤ)
    (cut : ∀ S : Finset V, S.Nonempty → S ≠ univ → t ≤ (bidirected_multigraph_edge_cut s d S).card)
    (hr : ∀ e, 1 ≤ r e ∧ r e < (q : ℤ))
    (flow : ∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow s d u w r v)
    (bal : (q : ℤ) ∣ bidirected_oriented_negative_sum u w r) :
    bidirected_modular_flow_has_bounded_lift s d u w q B r := by
  classical
  let i:=Fintype.equivFin V
  let j:=Fintype.equivFin E
  let s' := fun e => i (s (j.symm e))
  let d' := fun e => i (d (j.symm e))
  let u' := fun e => u (j.symm e)
  let w' := fun e => w (j.symm e)
  have net (x : Fin (Fintype.card E) → ℤ) (v : V) :
      bidirected_multigraph_net_flow s' d' u' w' x (i v) =
      bidirected_multigraph_net_flow s d u w (fun e => x (j e)) v := by
    unfold bidirected_multigraph_net_flow
    rw [← j.sum_comp]
    simp [s',d',u',w',i.injective.eq_iff]
  have conn (S : Finset (Fin (Fintype.card V))) (ne : S.Nonempty) (proper : S ≠ univ) :
      t ≤ (bidirected_multigraph_edge_cut s' d' S).card := by
    let T:=S.image i.symm
    have mem (v : V) : v∈T ↔ i v∈S := by
      simpa only [Equiv.symm_apply_apply] using (i.symm.injective.mem_finset_image (s:=S) (a:=i v))
    have pt : T≠univ := by
      intro h
      apply proper
      apply eq_univ_of_forall
      intro v
      obtain ⟨x,rfl⟩:=i.surjective v
      exact (mem x).mp (by rw [h]; exact mem_univ _)
    have eq : (bidirected_multigraph_edge_cut s' d' S).image j.symm =
        bidirected_multigraph_edge_cut s d T := by
      ext e
      obtain ⟨x,rfl⟩:=j.symm.surjective e
      rw [j.symm.injective.mem_finset_image]
      simp only [bidirected_multigraph_edge_cut,mem_filter,mem_univ,s',d',mem]
    have h:=cut T (ne.image i.symm) pt
    rwa [←eq,card_image_of_injective _ j.symm.injective] at h
  have neg : bidirected_oriented_negative_sum u' w' (fun e => r (j.symm e)) =
      bidirected_oriented_negative_sum u w r := by
    unfold bidirected_oriented_negative_sum
    rw [←j.sum_comp]
    simp [u',w']
  have nf (v) : (q : ℤ) ∣ bidirected_multigraph_net_flow s' d' u' w' (fun e => r (j.symm e)) v := by
    obtain ⟨x,rfl⟩:=i.surjective v
    rw [net]
    simpa using flow x
  obtain ⟨x,hx,hb⟩:=prescribed_signed_flow_lift_sharp_bound_sufficiency q t B hq ht bound
    _ _ s' d' u' w' (fun e => r (j.symm e)) conn (fun e => hr _) nf (neg.symm ▸ bal)
  exact ⟨fun e => x (j e),fun v => (net x v).symm.trans (hx _),fun e => by simpa using hb (j e)⟩
