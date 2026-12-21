import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileLongObstruction
import AFTD.Kb.Tcs.ColoringProfileLargeCutoff
import AFTD.Kb.Tcs.ColoringProfileShortDeletionBound
import AFTD.Kb.Tcs.IsSunflower

/-!
# coloring_profile_large_zero

Topic: information   Node: e2ea21a3d64b

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Consider t ≥ 2000000 rows of size c ≥ 2 covering the alphabet, and W normalized to one at the empty set and satisfying the negative-activity deletion recurrence. For 0 < z with cz < 1 satisfying the integer-core inequalities, W on the alphabet is nonpositive if and only if it is zero and the profile is a sunflower whose core size x < c gives equality xz = (1−(c−x)z)^t.
-/

namespace ColoringLong
open Finset
variable {q t c : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}

lemma common_subtract
    (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (K : Finset (Fin q)) (hK : ∀ I ∈ F, K ⊆ I) :
    W univ = W (univ \ K) - K.card * z := by
  have aux (A : Finset (Fin q)) (hA : A ⊆ K) :
      W ((univ \ K) ∪ A) = W (univ \ K) - A.card * z := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      have hxK := hA (mem_insert_self x A)
      have he : F.filter (fun I => x ∈ I) = F :=
        filter_eq_self.mpr fun I hI => hK I hI hxK
      have hf : (univ \ K) ∪ insert x A = insert x ((univ \ K) ∪ A) := by ext; simp
      rw [hf, recW _ _ (by simp [hxK,hx]), he, hcov, Finset.sdiff_eq_empty_iff_subset.mpr (subset_univ _), hem,
        ih ((subset_insert ..).trans hA),card_insert_of_notMem hx]
      push_cast
      ring
  simpa only [sdiff_union_of_subset (subset_univ K)] using aux K (Subset.refl _)

lemma petals (hcard : F.card = t)
    (hsize : ∀ I ∈ F, I.card = c) (K : Finset (Fin q)) (hK : ∀ I ∈ F, K ⊆ I) :
    (∏ I ∈ F, (1 - (((univ \ K) ∩ I).card : ℝ)*z)) =
      (1 - ((c : ℝ)-K.card)*z)^t := by
  rw [← hcard, ← prod_const]
  refine prod_congr rfl fun I hi => ?_
  have he : (univ \ K) ∩ I = I \ K := by ext; simp [and_comm]
  rw [he,card_sdiff_of_subset (hK I hi),Nat.cast_sub (card_le_card (hK I hi)),hsize I hi]

lemma of_sun (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (K : Finset (Fin q)) (hK : IsSunflower F K) :
    W univ = (1 - ((c : ℝ)-K.card)*z)^t - K.card * z := by
  have hi (I) (hI : I ∈ F) (x) (hx : x ∈ univ \ K) (hxi : x ∈ I) :
      F.filter (fun J => x ∈ J) = {I} := by
    ext J
    simp only [mem_filter,mem_singleton]
    constructor
    · intro h
      by_contra hne
      have hm := mem_inter.mpr ⟨h.2,hxi⟩
      rw [hK.2 J h.1 I hI hne] at hm
      exact (mem_sdiff.mp hx).2 hm
    · rintro rfl
      exact ⟨hI,hxi⟩
  rw [common_subtract hcov hem recW K hK.1, ColoringShort.isolated recW _ _ hi,
    hcov, Finset.sdiff_eq_empty_iff_subset.mpr (subset_univ _),hem,mul_one,petals hcard hsize K hK.1]

end ColoringLong

open Finset in
theorem coloring_profile_large_zero
    {q t c : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (ht : 2000000 ≤ t) (hc : 2 ≤ c) (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) :
    W univ ≤ 0 ↔ (W univ = 0 ∧ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * z = (1 - ((c : ℝ) - K.card) * z) ^ t) := by
  refine ⟨fun hbad => ?_,fun h => h.1.le⟩
  obtain ⟨k,hk,hkt,htiny,hstart⟩ := coloring_profile_large_cutoff t c ht hc z hz hcz hcore
  let K := univ.filter (fun x : Fin q => k ≤ (F.filter (fun I => x ∈ I)).card)
  have hK (I) (hI : I ∈ F) : K ⊆ I := by
    intro x hx
    have he := coloring_profile_long_obstruction hsize hcard hem recW hk hkt hc hz hcz htiny
      hstart hcore hbad x (mem_filter.mp hx).2
    exact (mem_filter.mp (show I ∈ F.filter (fun J => x ∈ J) by rw [he]; exact hI)).2
  have hkc : K.card < c := by
    obtain ⟨I,hI,J,hJ,hne⟩ := one_lt_card.mp (show 1 < F.card by omega)
    by_contra! hh
    exact hne ((eq_of_subset_of_card_le (hK I hI) ((hsize I hI).le.trans hh)).symm.trans
      (eq_of_subset_of_card_le (hK J hJ) ((hsize J hJ).le.trans hh)))
  have hs (x) (hx : x ∈ univ \ K) : (F.filter (fun I => x ∈ I)).card ≤ k :=
    le_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hdel := (coloring_profile_short_deletion_bound
    (fun I hi => (hsize I hi).le) hem recW (show 1 ≤ k by omega) (by omega)
    hz htiny (univ \ K) hs F (Subset.refl _)).2
  dsimp only at hdel
  rw [hcov,Finset.sdiff_eq_empty_iff_subset.mpr (subset_univ _),hem,one_mul, Nat.sub_self, pow_zero,mul_one,
    ColoringLong.petals hcard hsize K hK] at hdel
  have hval := ColoringLong.common_subtract hcov hem recW K hK
  have hpoly := hcore _ hkc
  have heq : (1 - ((c : ℝ)-K.card)*z)^t = W (univ \ K) := by
    linarith only [hbad,hval,hpoly,hdel.1]
  refine ⟨by linarith only [heq,hval,hpoly,hbad], K, ⟨hK,?_⟩,hkc,by
    linarith only [heq,hval,hpoly,hbad]⟩
  intro I hI J hJ hne
  refine Subset.antisymm ?_ (subset_inter (hK I hI) (hK J hJ))
  intro x hx
  by_contra hn
  have hpriv := hdel.2 heq I hI x (mem_sdiff.mpr ⟨mem_univ _,hn⟩) (mem_inter.mp hx).1
  have hm : J ∈ F.filter (fun L => x ∈ L) := mem_filter.mpr ⟨hJ,(mem_inter.mp hx).2⟩
  rw [hpriv,mem_singleton] at hm
  exact hne hm.symm
