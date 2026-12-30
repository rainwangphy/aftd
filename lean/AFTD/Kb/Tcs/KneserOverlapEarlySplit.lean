import AFTD.Prelude

/-!
# kneser_overlap_early_split

Topic: combinatorics   Node: 7fb8450a611c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

For a finite set S of natural numbers and s≤|S| one can write S=U∪V where |U|=s and each member of U is less than every member of V.
-/

open Finset in
theorem kneser_overlap_early_split (S : Finset ℕ) (s : ℕ) (hs : s ≤ S.card) :
    ∃ U V : Finset ℕ, U ∪ V = S ∧ U.card = s ∧
      (∀ u ∈ U, ∀ v ∈ V, u < v) := by
  classical
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq hs
  obtain ⟨U,hu,min⟩ := exists_min_image (S.powersetCard s) (fun T => ∑ x ∈ T, x)
    ⟨R,mem_powersetCard.mpr ⟨hR,hr⟩⟩
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hu
  refine ⟨U,S \ U,union_sdiff_of_subset sub,eq,?_⟩
  intro u h v hv
  obtain ⟨vs,nu⟩ := mem_sdiff.mp hv
  have notmem : v ∉ U.erase u := fun f => nu (mem_of_mem_erase f)
  have it : insert v (U.erase u) ∈ S.powersetCard s := by
    refine mem_powersetCard.mpr ⟨insert_subset vs (Subset.trans (erase_subset _ _) sub),?_⟩
    rw [card_insert_of_notMem notmem,card_erase_add_one h,eq]
  have le := min _ it
  rw [sum_insert notmem,← add_sum_erase U (fun x => x) h] at le
  have ne : u ≠ v := by rintro rfl; contradiction
  omega
