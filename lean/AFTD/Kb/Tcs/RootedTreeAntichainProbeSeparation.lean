import AFTD.Prelude
import AFTD.Kb.Tcs.MultisetProbeProductSeparation
import AFTD.Kb.Tcs.G

/-!
# rooted_tree_antichain_probe_separation

Topic: graphs   Node: 72fa8aa7e144

Provenance: helper lemma. Rooted-hierarchy separating invariants for OP-2803. Compare the invariant theory of iterated symmetric wreath products, Quarterly Journal of Mathematics 50 (1999), 93–105.

For unordered rooted trees of arbitrary bounded height with rational marks, take constants and the root mark as probes. Recursively allow products over children of the same probe one height lower, and take rational linear spans. Equality of every such probe is sufficient to reconstruct the entire marked rooted hierarchy, allowing arbitrary repeated marks, unary vertices and empty child multisets.
-/

open Finset
/- Rationally marked unordered rooted trees of height at most h, with the empty
multiset permitted at any inner level. -/
def markedHierarchy : ℕ → Type
  | 0 => ℚ
  | h+1 => ℚ × Multiset (markedHierarchy h)

/- Linear combinations of constants, the current root mark, and products of a
common probe over disjoint children. Their monomials select an antichain of sites. -/
noncomputable def hierarchyAntichainProbes : (h : ℕ) → Submodule ℚ (markedHierarchy h → ℚ)
  | 0 => Submodule.span ℚ {(1 : ℚ → ℚ),id}
  | h+1 =>
    Submodule.span ℚ ({(1 : markedHierarchy (h+1) → ℚ),Prod.fst} ∪
      {g | ∃ f ∈ hierarchyAntichainProbes h, g = fun x => (x.2.map f).prod})

theorem hierarchy_probes_one (h : ℕ) : (1 : markedHierarchy h → ℚ) ∈ hierarchyAntichainProbes h := by
  cases h with
  | zero => exact Submodule.subset_span (Or.inl rfl)
  | succ h => exact Submodule.subset_span (Or.inl (Or.inl rfl))

open Finset SimpleGraph in
theorem rooted_tree_antichain_probe_separation (h : ℕ) (s t : markedHierarchy h)
    (he : ∀ f ∈ hierarchyAntichainProbes h, f s=f t) : s=t := by
  induction h with
  | zero =>
    exact he id (Submodule.subset_span (Or.inr rfl))
  | succ h ih =>
    apply Prod.ext
    · exact he Prod.fst (Submodule.subset_span (Or.inl (Or.inr rfl)))
    · apply multiset_probe_product_separation (hierarchyAntichainProbes h) (hierarchy_probes_one h)
      · intro x y hne
        by_contra! hh
        exact hne (ih x y hh)
      · intro f hf
        exact he (fun x => (x.2.map f).prod) (Submodule.subset_span (Or.inr ⟨f,hf,rfl⟩))
