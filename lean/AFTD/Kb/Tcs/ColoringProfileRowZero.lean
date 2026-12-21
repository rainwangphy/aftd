import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRowObstruction
import AFTD.Kb.Tcs.ColoringProfileRowDeletionBound
import AFTD.Kb.Tcs.ColoringProfileLargeZero
import AFTD.Kb.Tcs.IsSunflower

/-!
# coloring_profile_row_zero

Topic: information   Node: 3c49fa41c869

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let t rows of size c ≥ 2 cover the alphabet and W satisfy the normalized negative-activity recurrence. Suppose there are 2 ≤ k < t, g ≥ 1, 0 < e ≤ 1, h > 0 with z > 0, cz < 1, h ≤ 1−cz g^(k−2), g(1−(c−1)z g^(k−2)) ≥ 1 and g^m < 1+ehm for integers 1 ≤ m ≤ k−2. If kcz ≤ 1, tcz < k(1−ecz)^(t−k) and all integer-core tests hold, W of the alphabet is nonpositive if and only if it is zero and the rows form a sunflower whose core has size x < c giving equality in the test at z.
-/

open Finset in
theorem coloring_profile_row_zero
    {q t c : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    {k : ℕ} {g h e : ℝ} (hk : 2 ≤ k) (hkt : k < t) (hc : 2 ≤ c) (hz : 0 < z) (hg : 1 ≤ g)
    (he : 0 < e) (he' : e ≤ 1) (hh : 0 < h)
    (hfull : h ≤ 1-c*z*g^(k-2))
    (hmiss : 1 ≤ g*(1-((c : ℝ)-1)*z*g^(k-2)))
    (hslope : ∀ m : ℕ, 0 < m → m ≤ k-2 → g^m < 1+e*h*m)
    (hcz : c*z < 1) (hkr : (k : ℝ)*(c*z) ≤ 1)
    (hstart : (t : ℝ)*(c*z) < k*(1-e*c*z)^(t-k))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) :
    W univ ≤ 0 ↔ (W univ = 0 ∧ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * z = (1 - ((c : ℝ) - K.card) * z) ^ t) := by
  refine ⟨fun hbad => ?_,fun h => h.1.le⟩
  let K := univ.filter (fun x : Fin q => k ≤ (F.filter (fun I => x ∈ I)).card)
  have hK (I) (hI : I ∈ F) : K ⊆ I := by
    intro x hx
    have he := coloring_profile_row_obstruction hsize hcard hcov hem recW hk hkt hc hz hg he he' hh hfull hmiss hslope hcz hkr
      hstart hcore hbad x (mem_filter.mp hx).2
    exact (mem_filter.mp (show I ∈ F.filter (fun J => x ∈ J) by rw [he]; exact hI)).2
  have hkc : K.card < c := by
    obtain ⟨I,hI,J,hJ,hne⟩ := one_lt_card.mp (show 1 < F.card by omega)
    by_contra! hh
    exact hne ((eq_of_subset_of_card_le (hK I hI) ((hsize I hI).le.trans hh)).symm.trans
      (eq_of_subset_of_card_le (hK J hJ) ((hsize J hJ).le.trans hh)))
  have hs (x) (hx : x ∈ univ \ K) : (F.filter (fun I => x ∈ I)).card < k :=
    lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hdel := (coloring_profile_row_deletion_bound
    (fun I hi => (hsize I hi).le) hcov hem recW (by omega) hz hg he he' hh hfull hmiss hslope (univ \ K) hs F (Subset.refl _)).2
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
