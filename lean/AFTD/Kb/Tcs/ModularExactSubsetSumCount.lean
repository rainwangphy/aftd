import AFTD.Prelude

/-!
# modular_exact_subset_sum_count

Topic: combinatorics   Node: 935e3edbf861

Provenance: formalization of a published result. Source: scout/2612-47194-radius-and-enumeration-of-modular-subset-sum-sets-near-powe.md

For integers $t \\ge 1$ and $n \\ge 1$, $F_t(n)$ is the number of $n$-element subsets $S$ of $\\mathbb{Z}/(2^n + t)\\mathbb{Z}$ such that the map $X \\mapsto \\sum_{x \\in X} x$ on the powerset of $S$ is injective.
-/

/-- The number F_t(n) of n-element subsets S of ZMod (2^n + t) whose subset sums are all distinct. -/
def modular_exact_subset_sum_count (t n : ℕ) : ℕ :=
  (((Finset.univ : Finset (ZMod (2^n + t))).powersetCard n).filter
    (fun S => ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset, (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y)).card
