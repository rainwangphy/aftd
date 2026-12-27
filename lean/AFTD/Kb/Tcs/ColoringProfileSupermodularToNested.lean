import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileHittingToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileLayerCost
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_supermodular_to_nested

Topic: information   Node: 3226bc1a7774

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Obtain the subset values at the first zero. Their restriction to complements of row unions satisfies the deletion law. Use the layer cost inequality and the anchor construction.

Let t and n be natural numbers and A an indexed family of rows, one subset of Fin n for each i in Fin t. Let h be an index with |A i| ≤ |A h| for every i. Suppose the rows all have at least two letters and Finset.univ.biUnion A = Finset.univ. Let z be an independence radius of the covered graph of the set of rows of A. Suppose that for every W satisfying ColoringScan.Model (Finset.univ.image A) z W one has ColoringLayer.convexAbove h (ColoringLayer.residual A W). That is, evaluating W after deleting the union of a set of rows is supermodular on sets of indices containing h. Then there exist a natural number q, a family D of rows indexed by Fin t on Fin q, and a real r ≤ z such that D is injective, |D i| = |A i| for each i, Finset.univ.biUnion D = Finset.univ, and r is an independence radius of the covered graph of the set of rows of D. Moreover for every two letters x,y of Fin q each occurring in at least two rows of D, the set of indices i with x in D i is contained in the set of indices i with y in D i, or conversely.
-/

open Finset ColoringLayer in
theorem coloring_profile_supermodular_to_nested {t n : ℕ} (A : Fin t → Finset (Fin n))
    (h : Fin t) (top : ∀ i, (A i).card ≤ (A h).card)
    (size : ∀ i, 2 ≤ (A i).card) (cover : univ.biUnion A = univ)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z)
    (sup : ∀ W, ColoringScan.Model (univ.image A) z W → convexAbove h (residual A W)) :
    ∃ (q : ℕ) (D : Fin t → Finset (Fin q)) (r : ℝ),
      Function.Injective D ∧ (∀ i, (D i).card = (A i).card) ∧ univ.biUnion D = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r ∧
      (let B := fun x : Fin q => univ.filter (fun i : Fin t => x ∈ D i)
       ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x) ∧ r ≤ z := by
  obtain ⟨W,m⟩ := ColoringScan.ofRadius hz
  obtain ⟨k,v,b⟩ := coloring_profile_layer_cost A h top hz.1 (ColoringAnchor.rowLimit hz)
    _ (law cover m) (sup W m)
  exact coloring_profile_anchor_cost size hz.1 (ColoringAnchor.rowLimit hz) v b
