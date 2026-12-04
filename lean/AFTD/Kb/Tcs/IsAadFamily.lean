import AFTD.Prelude
import AFTD.Kb.Tcs.IsPartialSpread

/-!
# is_aad_family

Topic: combinatorics   Node: 105f047a69a9

Provenance: formalization of a published result. Source: arXiv:2612.03583 Definition 1.1

For an arbitrary field F and an arbitrary vector space V over F of dimension n, a finite family ℱ of F-submodules of V is an [n, k, L]-AAD family if it is a partial k-spread (is_partial_spread k ℱ) and for every U in ℱ and every vector v in V with v ∉ U, the number of members W in ℱ whose affine coset v + U meets W (meaning (v +ᵥ ↑U ∩ ↑W).Nonempty) is at most L.
-/

open scoped Pointwise Classical in
/-- An [n, k, L]-AAD family is a partial k-spread in an n-dimensional space where each coset v + U (v ∉ U) meets at most L members. -/
def is_aad_family {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (n k L : ℕ) (ℱ : Finset (Submodule F V)) : Prop :=
  open scoped Pointwise in
  Module.finrank F V = n ∧
  is_partial_spread k ℱ ∧
  ∀ U ∈ ℱ, ∀ v : V, v ∉ U →
    (ℱ.filter (fun W => ((v +ᵥ (U : Set V)) ∩ (W : Set V)).Nonempty)).card ≤ L
