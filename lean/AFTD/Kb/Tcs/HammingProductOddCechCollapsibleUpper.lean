import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductOddCechFacesEqTubeDownclosure
import AFTD.Kb.Tcs.FiniteGeneratorIncidenceChainCollapse
import AFTD.Kb.Tcs.HammingEdgeTubeFilteredThresholdRepresentation
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingProductEdgeTubes
import AFTD.Kb.Tcs.HammingProductSkewPairBound
import AFTD.Kb.Tcs.HammingProductCechFaces

/-!
# hamming_product_odd_cech_collapsible_upper

Topic: combinatorics   Node: 9922a4a445f8

Provenance: helper lemma. step towards hamming_product_odd_cech_collapsibility_bounds

The Čech face family of a Hamming product at odd scale 2k+1 collapses to the empty family using elementary collapses of face size at most (k+3)*2^k - 1.
-/

open Finset
open HammingOddGenerators HammingTubeFeatures

/-- The Čech face family of a Hamming product at odd scale 2k+1 collapses to the empty family using elementary collapses of face size at most (k+3)*2^k - 1. -/
theorem hamming_product_odd_cech_collapsible_upper (n k : ℕ) (q : Fin n → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hk : k < n) :
    Relation.ReflTransGen (finite_face_elementary_collapse ((k + 3) * 2 ^ k - 1))
      (hamming_product_cech_faces q (2 * k + 1)) ∅ := by
  classical
  let W := HammingOddGenerators.Word q
  let C := hamming_product_edge_tubes q k
  let b := (k+3)*2^k-1
  rw [hamming_product_odd_cech_faces_eq_tube_downclosure]
  by_cases hfull : (univ : Finset W) ∈ C
  · have he : ((univ : Finset W).powerset.filter fun F => ∃ G ∈ C, F ⊆ G) = univ.powerset := by
      apply filter_true_of_mem; exact fun F _ => ⟨univ,hfull,subset_univ _⟩
    change Relation.ReflTransGen (finite_face_elementary_collapse b) _ ∅
    rw [show ((univ : Finset W).powerset.filter fun F => ∃ G ∈ hamming_product_edge_tubes q k, F ⊆ G) = univ.powerset from he]
    apply Relation.ReflTransGen.single
    refine ⟨∅,mem_powerset.mpr (empty_subset _),by simp,⟨univ,mem_powerset_self _,empty_subset _,fun _ _ _ => subset_univ _⟩,?_⟩
    simp
  · apply finite_generator_incidence_chain_collapse C b
    intro t x g hg hdiag hcross
    choose u v ha ht using fun j => (generators k _).mp (hg j)
    obtain ⟨P,L,hL⟩ := hamming_edge_tube_filtered_threshold_representation n k q
    have hex : ∃ y : W, y ∉ g (Fin.last t) := by
      by_contra! h
      have he : g (Fin.last t) = univ := eq_univ_of_forall h
      exact hfull (he ▸ hg (Fin.last t))
    obtain ⟨y,hy⟩ := hex
    let X : Fin (t+1) → W := Fin.snoc x y
    have zn (j : Fin (t+1)) (w : W) : L (u j) (v j) (P w) = 0 ↔ w ∈ g j := by
      rw [hL _ _ (ha j),ht j,mem_tube]
    have hn (i : Fin (t+1)) : L (u i) (v i) (P (X i)) ≠ 0 := by
      apply mt (zn i _).mp
      induction i using Fin.lastCases with
      | last => simpa [X] using hy
      | cast i => simpa [X] using hdiag i
    have hz (i j : Fin (t+1)) (hij : i<j) : L (u j) (v j) (P (X i)) = 0 := by
      apply (zn j _).mpr
      induction i using Fin.lastCases with
      | last => exact False.elim (Nat.not_lt_of_ge (Fin.le_last j) hij)
      | cast i => simpa [X] using hcross i j hij
    have hh := triangular (t+1) (fun i => P (X i)) (fun i => L (u i) (v i)) hn hz
    rw [slot_card] at hh
    dsimp [b]; omega
