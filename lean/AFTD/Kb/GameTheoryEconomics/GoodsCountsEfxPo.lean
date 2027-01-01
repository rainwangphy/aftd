import AFTD.Prelude

/-!
# goods_counts_efx_po

Topic: fair_division   Node: b1fc9567db13

Provenance: formalization of a published result. Source: arXiv:2612.48002, Definition 1 and §8. Bundles are represented by counts of indistinguishable copies and valuations by rational entries.

For any n k : ℕ, supplies m : Fin k → ℕ, values v : Fin n → Fin k → ℚ and allocation x : Fin n → Fin k → ℕ, let V(i,z) = ∑ j, v i j * (z j : ℚ). A count matrix y is complete when ∀ j, ∑ i, y i j = m j. The predicate says x is complete, for all distinct agents i and h and all types j with 0 < x h j one has V(i,x h) - v i j ≤ V(i,x i), and there is no complete natural matrix y with V(i,x i) ≤ V(i,y i) for every i and V(i,x i) < V(i,y i) for some i.
-/

def goods_counts_efx_po {n k : ℕ} (m : Fin k → ℕ) (v : Fin n → Fin k → ℚ)
    (x : Fin n → Fin k → ℕ) : Prop :=
  let complete := fun y : Fin n → Fin k → ℕ => ∀ j, ∑ i, y i j = m j
  let val := fun (i : Fin n) (z : Fin k → ℕ) => ∑ j, v i j * (z j : ℚ)
  complete x ∧
    (∀ i h, i ≠ h → ∀ j, 0 < x h j → val i (x h) - v i j ≤ val i (x i)) ∧
    ¬ ∃ y : Fin n → Fin k → ℕ, complete y ∧
      (∀ i, val i (x i) ≤ val i (y i)) ∧ ∃ i, val i (x i) < val i (y i)
