import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailSectionMixture

/-!
# kneser_tail_weighted_sections

Topic: combinatorics   Node: 4bc3c19cba95

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For finitely many families of subsets of Fin m, each on its prescribed rank and subject to any specified pairs of cross-intersection constraints, one can replace each by an empty family, a star on a prescribed common point, or the whole of its rank. All constraints persist and the sum of sizes with any fixed natural weights does not decrease.
-/

open Finset in
theorem kneser_tail_weighted_sections {ι : Type*} [Fintype ι] {m : ℕ} (p : Fin m)
    (E : ι → ι → Prop) (r w : ι → ℕ) (F : ι → Finset (Finset (Fin m)))
    (hf : ∀ i, (F i : Set (Finset (Fin m))).Sized (r i))
    (hc : ∀ i j, E i j → ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y) :
    ∃ G : ι → Finset (Finset (Fin m)),
      (∀ i, G i = ∅ ∨ G i = (powersetCard (r i) univ).filter (fun X => p ∈ X) ∨
          G i = powersetCard (r i) univ) ∧
      (∀ i j, E i j → ∀ X ∈ G i, ∀ Y ∈ G j, ¬Disjoint X Y) ∧
      (∑ i, w i * (F i).card) ≤ ∑ i, w i * (G i).card := by
  obtain ⟨M,G,hM,hs,hc',ha⟩ := kneser_tail_section_mixture p E r F hf hc
  have av : ∑ _t ∈ range M, (∑ i, w i * (F i).card) =
      ∑ t ∈ range M, ∑ i, w i * (G t i).card := by
    rw [sum_const,card_range,smul_eq_mul,mul_sum,sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,ha,mul_left_comm]
  obtain ⟨t,ht,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hM.ne') av.le
  exact ⟨G t,hs t (mem_range.mp ht),hc' t (mem_range.mp ht),h⟩
