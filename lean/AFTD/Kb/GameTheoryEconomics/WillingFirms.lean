import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ManyToManyMatching

/-!
# willingFirms

Topic: matching_markets   Node: 2fb4a1c6a7ac

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

For a worker w : W and a many-to-many matching μ, the set of willing firms willingFirms C_F μ w is the finite set of all firms f : F such that w ∈ C_F f (insert w (μ.firm f)).
-/

/-- The set of firms willing to hire worker w under matching mu. -/
def willingFirms {F W : Type*} [Fintype F] [DecidableEq F] [DecidableEq W]
    (C_F : F → Finset W → Finset W) (μ : ManyToManyMatching F W) (w : W) : Finset F :=
  Finset.univ.filter (fun f => w ∈ C_F f (insert w (μ.firm f)))
