import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_hole_singleton_loss_exit_on_any_four_sites

Topic: graphs   Node: e84c7e69ec40

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. Specialize the dominated-region deployment to the singleton containing the robber.

Let k be at least six and fix an induced k-cycle in a graph without an induced path on k vertices. A far robber has no cycle contact and each neighbor of the robber has a cycle contact. If the cops on sites 3 through k−1 lose, then for any four cycle sites and any neighbor p of the robber, there is another neighbor q nonadjacent to p whose cycle contacts all lie in the four chosen sites.
-/

theorem pk_free_hole_singleton_loss_exit_on_any_four_sites {V : Type*} (G : SimpleGraph V)
    {k : Nat} [NeZero k] (hk : 6≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r)
    (S : Finset (Fin k)) (card : S.card=4) (p : V) (rp : G.Adj r p) :
    ∃ q, G.Adj r q ∧ q≠p ∧ ¬G.Adj p q ∧ ∀ i : Fin k, G.Adj q (f i) → i∈S := by
  obtain ⟨q,_,⟨x,hx,xq⟩,qp,pq,_,hits⟩:=pk_free_hole_dominated_region_loss_exit_on_any_four_sites G hk hp f {r}
    (fun x hx => (show x=r from hx) ▸ far)
    (fun z _ ⟨x,hx,xz⟩ => single z ((show x=r from hx) ▸ xz))
    r rfl lose S card p (single p rp) (fun x hx => Or.inr ((show x=r from hx) ▸ rp.symm))
  exact ⟨q,(show x=r from hx) ▸ xq,qp,pq,hits⟩
