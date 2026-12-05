import AFTD.Prelude

/-!
# IsSubmodularOverSignals

Topic: mechanism_design   Node: f9ca697ae472

Provenance: formalization of a published result. Source: arXiv:2612.01633 Definition 2.5

For bidders ι with bidder-dependent preordered signal spaces S : ι → Type*, a valuation profile v : ι → ((k : ι) → S k) → ℝ is submodular over signals (SOS) if for all bidders j, i : ι, all signal profiles u, z : (k : ι) → S k with u ≤ z, and all signals ai ≤ bi in S i for bidder i, v j (Function.update z i bi) - v j (Function.update z i ai) ≤ v j (Function.update u i bi) - v j (Function.update u i ai).
-/

/-- Submodularity over signals (SOS) for interdependent valuations -/
def IsSubmodularOverSignals {ι : Type*} [DecidableEq ι] (S : ι → Type*) [∀ i, Preorder (S i)]
    (v : ι → ((k : ι) → S k) → ℝ) : Prop := ∀ (j i : ι) (u z : (k : ι) → S k) (ai bi : S i), u ≤ z → ai ≤ bi →
    v j (Function.update z i bi) - v j (Function.update z i ai) ≤
      v j (Function.update u i bi) - v j (Function.update u i ai)
