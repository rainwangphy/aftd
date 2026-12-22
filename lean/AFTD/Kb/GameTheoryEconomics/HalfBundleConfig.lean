import AFTD.Prelude

/-!
# HalfBundleConfig

Topic: fair_division   Node: f229b22ddc84

Provenance: helper lemma. step towards subadditive_half_bundle_conditional_lottery_six_sevenths

A half-bundle configuration for n agents and m items: a tuple of requests S and a tuple of allocations A with A i ⊆ S i for every agent i and the allocation sets A i, A j pairwise disjoint for i ≠ j.
-/

/-- The finite type of per-outcome half-bundle configurations (request tuple `S`, allocation tuple `A`); `cfg.1.1` is the request tuple and `cfg.1.2` the allocation tuple. -/
abbrev HalfBundleConfig (n m : ℕ) : Type := { x : (Fin n → Finset (Fin m)) × (Fin n → Finset (Fin m)) //
    (∀ i, x.2 i ⊆ x.1 i) ∧ (∀ i j, i ≠ j → Disjoint (x.2 i) (x.2 j)) }
