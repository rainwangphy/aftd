import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ManyToManyMatching
import AFTD.Kb.GameTheoryEconomics.WillingFirms

/-!
# IsWorkerQuasiStable

Topic: matching_markets   Node: e9fe06eb649a

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

A many-to-many matching μ is worker-quasi-stable if it is individually rational for firms (C_F f (μ.firm f) = μ.firm f for all f : F) and for workers (C_W w (μ.worker w) = μ.worker w for all w : W), and for every worker w : W and every finite set of firms T ⊆ willingFirms C_F μ w, μ.worker w ⊆ C_W w (μ.worker w ∪ T).
-/

/-- Worker-quasi-stability of a matching. -/
def IsWorkerQuasiStable {F W : Type*} [Fintype F] [DecidableEq F] [DecidableEq W]
    (C_F : F → Finset W → Finset W) (C_W : W → Finset F → Finset F)
    (μ : ManyToManyMatching F W) : Prop :=
  (∀ f : F, C_F f (μ.firm f) = μ.firm f) ∧
  (∀ w : W, C_W w (μ.worker w) = μ.worker w) ∧
  ∀ (w : W) (T : Finset F), T ⊆ willingFirms C_F μ w → μ.worker w ⊆ C_W w (μ.worker w ∪ T)
