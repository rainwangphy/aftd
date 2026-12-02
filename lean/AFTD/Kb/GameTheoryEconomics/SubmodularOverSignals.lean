import AFTD.Prelude

/-!
# SubmodularOverSignals

Topic: mechanism_design   Node: dafcd1408b9c

Provenance: formalization of a published result. Source: arXiv:2612.01633 Definition 2.5

A valuation function on a product of preordered signal spaces satisfies submodularity over signals (SOS) if for every coordinate i, any opponent profiles u and z with u_k ≤ z_k for all k ≠ i, and any signals a ≤ b in S_i, the marginal gain v(b, z_{-i}) - v(a, z_{-i}) is at most v(b, u_{-i}) - v(a, u_{-i}).
-/

/-- Submodularity over signals (SOS) for valuation functions on preordered signal spaces. -/
def SubmodularOverSignals {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Preorder (S i)]
    (v : ((k : ι) → S k) → ℝ) : Prop := ∀ (i : ι) (u z : (k : ι) → S k), (∀ k ≠ i, u k ≤ z k) →
    ∀ (a b : S i), a ≤ b →
      v (Function.update z i b) - v (Function.update z i a) ≤
      v (Function.update u i b) - v (Function.update u i a)
