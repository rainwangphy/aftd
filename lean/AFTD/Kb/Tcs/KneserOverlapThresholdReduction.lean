import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailWeightedSections
import AFTD.Kb.Tcs.KneserOverlapThresholdCover
import AFTD.Kb.Tcs.KneserOverlapThresholdClip

/-!
# kneser_overlap_threshold_reduction

Topic: combinatorics   Node: 0e01257ca869

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For a finite collection of families F(i) of r(i)-sets on an m-point block with traces Z(i), suppose every pair of sections with r(i)+r(j)+|Z(i) intersection Z(j)| ≤ m is cross-intersecting. Given natural weights and a mark p, there is a natural threshold a on the shared traces satisfying a(T)+a(T complement) ≤ m+1 and a(T) ≤ a(U) + |U minus T| for all T,U. Replacing F(i) by all r(i)-sets X with r(i) ≥ a(Z(i)) and either p in X or r(i)+a(Z(i) complement)>m does not decrease the weighted sum of sizes.
-/

open Finset in
theorem kneser_overlap_threshold_reduction {ι : Type*} [Fintype ι] {m l : ℕ}
    (p : Fin m) (Z : ι → Finset (Fin l)) (r w : ι → ℕ)
    (F : ι → Finset (Finset (Fin m)))
    (hf : ∀ i, (F i : Set (Finset (Fin m))).Sized (r i))
    (hc : ∀ i j, r i + r j + (Z i ∩ Z j).card ≤ m →
      ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y) :
    ∃ a : Finset (Fin l) → ℕ, (∀ T, a T + a Tᶜ ≤ m+1) ∧
      (∀ T U, a T ≤ a U + (U \ T).card) ∧
      (∑ i, w i * (F i).card) ≤ ∑ i, w i *
        ((powersetCard (r i) univ).filter (fun X =>
          a (Z i) ≤ r i ∧ (p ∈ X ∨ m < r i + a (Z i)ᶜ))).card := by
  obtain ⟨G,hs,hG,hw⟩ := kneser_tail_weighted_sections p
    (fun i j => r i + r j + (Z i ∩ Z j).card ≤ m) r w F hf hc
  obtain ⟨a,cap,lip,sub⟩ := kneser_overlap_threshold_cover p Z r G hs hG
  obtain ⟨b,hb,lb,le,hit⟩ := kneser_overlap_threshold_clip (m := m) a lip
  refine ⟨b,hb,lb,hw.trans (sum_le_sum ?_)⟩
  intro i _
  refine Nat.mul_le_mul_left _ (card_le_card ((sub i).trans ?_))
  intro X hX
  obtain ⟨hX,ha,hp⟩ := mem_filter.mp hX
  exact mem_filter.mpr ⟨hX,(le _).trans ha,hp.imp_right (hit _ _ ha)⟩
