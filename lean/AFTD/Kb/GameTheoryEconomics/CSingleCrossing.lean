import AFTD.Prelude

/-!
# CSingleCrossing

Topic: mechanism_design   Node: 57d0b5fc009a

Provenance: formalization of a published result. Source: arXiv:2612.01633 Definition 2.4

A valuation profile v satisfies c-single crossing for parameter c if for all bidders i and j, any profile s, and any signals a ≤ b in S_i, the valuation difference v_j(b, s_{-i}) - v_j(a, s_{-i}) is at most c * (v_i(b, s_{-i}) - v_i(a, s_{-i})).
-/

/-- c-single crossing condition for interdependent valuations. -/
def CSingleCrossing {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Preorder (S i)]
    (c : ℝ) (v : ι → ((k : ι) → S k) → ℝ) : Prop := ∀ (i j : ι) (s : (k : ι) → S k) (a b : S i), a ≤ b →
    v j (Function.update s i b) - v j (Function.update s i a) ≤
      c * (v i (Function.update s i b) - v i (Function.update s i a))
