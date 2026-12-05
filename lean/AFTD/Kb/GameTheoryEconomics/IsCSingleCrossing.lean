import AFTD.Prelude

/-!
# IsCSingleCrossing

Topic: mechanism_design   Node: fe00090232e2

Provenance: formalization of a published result. Source: arXiv:2612.01633 Definition 2.4

For bidders ι with bidder-dependent preordered signal spaces S : ι → Type*, a valuation profile v : ι → ((k : ι) → S k) → ℝ satisfies c-single crossing if for all bidders i, j : ι, all signal profiles s : (k : ι) → S k, and all signals ai ≤ bi in S i for bidder i, the valuation difference v j (Function.update s i bi) - v j (Function.update s i ai) is at most c * (v i (Function.update s i bi) - v i (Function.update s i ai)).
-/

/-- c-single crossing property for interdependent valuations -/
def IsCSingleCrossing {ι : Type*} [DecidableEq ι] (S : ι → Type*) [∀ i, Preorder (S i)] (c : ℝ)
    (v : ι → ((k : ι) → S k) → ℝ) : Prop := ∀ (i j : ι) (s : (k : ι) → S k) (ai bi : S i), ai ≤ bi →
    v j (Function.update s i bi) - v j (Function.update s i ai) ≤
      c * (v i (Function.update s i bi) - v i (Function.update s i ai))
