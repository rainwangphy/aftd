import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_marking_disjoint_factor

Topic: combinatorics   Node: 8824aac3efaf

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Independent marking over two disjoint color sets factors into nested expectations.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_marking_disjoint_factor (s : ℕ) (K H : Finset V) (g : Finset V → ℝ)
    (hKH : Disjoint K H) :
    TransversalLeaf.marking s (K ∪ H) g =
      TransversalLeaf.marking s K (fun Q =>
        TransversalLeaf.marking s H (fun R => g (Q ∪ R))) := by
  classical
  unfold TransversalLeaf.marking
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun P _ => (P ∩ K, P ∩ H))
      (fun QR _ => QR.1 ∪ QR.2) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro QR hQR
    simp only [Finset.mem_product, Finset.mem_powerset] at hQR
    simp only [Finset.mem_powerset]
    exact Finset.union_subset_union hQR.1 hQR.2
  · intro P hP
    have hsub := Finset.mem_powerset.mp hP
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.mp (hsub hx) with hxK | hxH
      · exact Or.inl ⟨hx, hxK⟩
      · exact Or.inr ⟨hx, hxH⟩
  · intro QR hQR
    obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hQR
    have hQ := Finset.mem_powerset.mp hQ
    have hR := Finset.mem_powerset.mp hR
    apply Prod.ext <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter]
    · constructor
      · rintro ⟨hx | hx, hxK⟩
        · exact hx
        · exact False.elim ((Finset.disjoint_left.mp hKH) hxK (hR hx))
      · intro hx
        exact ⟨Or.inl hx, hQ hx⟩
    · constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact False.elim ((Finset.disjoint_left.mp hKH) (hQ hx) hxH)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hR hx⟩
  · intro P hP
    have hsub := Finset.mem_powerset.mp hP
    have hparts : (P ∩ K) ∪ (P ∩ H) = P := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hsub hx) with hxK | hxH
        · exact Or.inl ⟨hx, hxK⟩
        · exact Or.inr ⟨hx, hxH⟩
    have hparts_dis : Disjoint (P ∩ K) (P ∩ H) :=
      hKH.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard : P.card = (P ∩ K).card + (P ∩ H).card := by
      conv_lhs => rw [← hparts, Finset.card_union_of_disjoint hparts_dis]
    have hQ : (P ∩ K).card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
    have hR : (P ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
    have hmissing : (K ∪ H).card - P.card =
        (K.card - (P ∩ K).card) + (H.card - (P ∩ H).card) := by
      rw [Finset.card_union_of_disjoint hKH, hcard]
      omega
    rw [hparts, hmissing, hcard, pow_add, pow_add]
    ring
