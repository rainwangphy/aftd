import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileWeightedFamily
import AFTD.Kb.Tcs.ColoringProfileDisjointMass
import AFTD.Kb.Tcs.ColoringProfileShortDeletionBound

/-!
# coloring_profile_budget_positive

Topic: information   Node: c6fd950ef5b0

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let rows of size c cover Fin q and W obey the normalized negative-activity recurrence with 0 < z and cz < 1. Let L be the letters appearing in at least two rows and S its complement. For each x ∈ L divide z by the product of 1−z|I ∩ S| over rows I containing x to obtain p(x). Let D(x) be the total p of shared letters with no row in common with x. If the sum over L of p(x)(1−exp(−D(x)))/D(x), using p(x) when D(x)=0, is less than 1 then W of the full alphabet is positive.
-/

open Finset in
theorem coloring_profile_budget_positive
    {c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ} {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcov : F.biUnion id = univ)
    (hz : 0 < z) (hcz : c*z < 1)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id)) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
    (∑ x ∈ L, p x * (let d := ∑ y ∈ L \ (B x).biUnion id, p y
                     if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1 →
    0 < W univ := by
  intro B L S p hbudget
  let N (x) := (B x).biUnion id
  have hN (x y : Fin q) : y ∈ N x ↔ ∃ I ∈ F, x ∈ I ∧ y ∈ I := by
    simp [N,B,and_assoc]
  have hs (x y) : x ∈ N y ↔ y ∈ N x := by
    rw [hN,hN]
    exact exists_congr fun I => and_congr_right fun _ => and_comm
  have hr (x) : x ∈ N x := by
    obtain ⟨I,hI,hx⟩ := mem_biUnion.mp (show x ∈ F.biUnion id by rw [hcov]; simp)
    exact (hN x x).mpr ⟨I,hI,hx,hx⟩
  let d (I : Finset (Fin q)) := 1 - ((S ∩ I).card : ℝ)*z
  have hd (I) (hi : I ∈ F) : 0 < d I := by
    have hle : ((S ∩ I).card : ℝ) ≤ c := by
      exact_mod_cast (card_le_card inter_subset_right).trans (hsize I hi).le
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hle hz.le).trans_lt hcz)
  have hpriv (I) (hi : I ∈ F) (x) (hx : x ∈ S) (hxi : x ∈ I) : B x = {I} := by
    have hlt : (B x).card < 2 := lt_of_not_ge (fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hsub : {I} ⊆ B x := singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,hxi⟩)
    exact (eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)).symm
  have hw : 0 < W S := by
    rw [ColoringShort.isolated recW S F hpriv,hcov,
      sdiff_eq_empty_iff_subset.mpr (subset_univ S),hem,mul_one]
    exact prod_pos hd
  have hp (x) (_ : x ∈ L) : 0 ≤ p x := (div_pos hz
    (prod_pos fun I hi => hd I (mem_filter.mp hi).1)).le
  obtain ⟨V,hemV,recV⟩ := coloring_profile_weighted_family L N p hs
  have pos := coloring_profile_disjoint_mass hs hr hp hemV recV hbudget
  have hnorm (T) (ht : T ⊆ L) : W (S ∪ T) = W S * V T 1 := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with he|⟨x,hx⟩
      · rw [he,union_empty,hemV,mul_one]
      let U := T.erase x
      have hu : U ⊂ T := erase_ssubset hx
      have hxL := ht hx
      have hxU : x ∉ U := notMem_erase _ _
      have hxS : x ∉ S := fun h => (mem_sdiff.mp h).2 hxL
      have hsub := (show U \ N x ⊆ U from sdiff_subset).trans hu.1
      let R := S ∪ (U \ N x)
      have hint (I) (hi : I ∈ B x) (y) (hy : y ∈ R) (hyi : y ∈ I) : y ∈ S := by
        rcases mem_union.mp hy with h|h
        · exact h
        exact False.elim ((mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨I,hi,hyi⟩))
      have hsep := ColoringShort.isolated recW R (B x) fun I hi y hy hyi =>
        hpriv I (mem_filter.mp hi).1 y (hint I hi y hy hyi) hyi
      have heq : R \ (B x).biUnion id = (S ∪ U) \ N x := by
        change R \ N x = _
        ext; simp only [R,mem_sdiff,mem_union]; tauto
      have hd' : (∏ I ∈ B x, (1 - ((R ∩ I).card : ℝ)*z)) = ∏ I ∈ B x, d I := by
        refine prod_congr rfl fun I hi => ?_
        have ht' : R ∩ I = S ∩ I := by
          ext y
          exact ⟨fun h => mem_inter.mpr ⟨hint I hi y (mem_inter.mp h).1 (mem_inter.mp h).2,
            (mem_inter.mp h).2⟩,fun h => mem_inter.mpr
              ⟨mem_union_left _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩⟩
        rw [ht']
      rw [heq,hd'] at hsep
      have ihN : W R = W S * V (U \ N x) 1 :=
        ih _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset hu) (hsub.trans ht)
      have hz' : z * W ((S ∪ U) \ N x) = p x * (W S * V (U \ N x) 1) := by
        rw [← ihN,hsep]
        change _ = (z / ∏ I ∈ B x, d I) * _
        have hprod : 0 < ∏ I ∈ B x, d I := prod_pos fun I hi => hd I (mem_filter.mp hi).1
        rw [← mul_assoc,div_mul_cancel₀ _ hprod.ne']
      have heT : T = insert x U := (insert_erase hx).symm
      rw [heT,union_insert,recW _ _ (by simp [hxS,hxU]),ih _ hu (hu.1.trans ht),
        recV U (hu.1.trans ht) x hxL hxU]
      change W S * V U 1 - z*W ((S ∪ U) \ N x) = _
      rw [hz']
      ring
  have hh := hnorm L (Subset.refl _)
  rw [show S ∪ L = univ from sdiff_union_of_subset (subset_univ _)] at hh
  rw [hh]
  exact mul_pos hw pos
