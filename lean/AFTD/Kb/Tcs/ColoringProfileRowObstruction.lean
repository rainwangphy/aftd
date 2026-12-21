import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRowDeletionBound
import AFTD.Kb.Tcs.ColoringProfileLowerEndpoint
import AFTD.Kb.Tcs.ColoringProfileLongObstruction

/-!
# coloring_profile_row_obstruction

Topic: information   Node: aec07af413e9

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let t rows of size c ≥ 2 cover the alphabet with W normalized at the empty set satisfying the negative-activity recurrence. Assume 2 ≤ k < t, z > 0, cz < 1, g ≥ 1, 0 < e ≤ 1, h > 0, h ≤ 1−cz g^(k−2), g(1−(c−1)z g^(k−2)) ≥ 1 and g^m < 1+ehm for all integers 1 ≤ m ≤ k−2. If kcz ≤ 1, tcz < k(1−ecz)^(t−k) and all integer-core tests hold at z then W of the full alphabet can be nonpositive only if every letter in at least k rows lies in all rows.
-/

open Finset in
theorem coloring_profile_row_obstruction
    {q t c k : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    {g h e : ℝ} (hk : 2 ≤ k) (hkt : k < t) (hc : 2 ≤ c) (hz : 0 < z) (hg : 1 ≤ g)
    (he : 0 < e) (he' : e ≤ 1) (hh : 0 < h)
    (hfull : h ≤ 1-c*z*g^(k-2))
    (hmiss : 1 ≤ g*(1-((c : ℝ)-1)*z*g^(k-2)))
    (hslope : ∀ m : ℕ, 0 < m → m ≤ k-2 → g^m < 1+e*h*m)
    (hcz : c*z < 1) (hkr : (k : ℝ)*(c*z) ≤ 1)
    (hstart : (t : ℝ)*(c*z) < k*(1-e*c*z)^(t-k))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (hbad : W univ ≤ 0) (x : Fin q) (hx : k ≤ (F.filter (fun I => x ∈ I)).card) :
    F.filter (fun I => x ∈ I) = F := by
  let B (y : Fin q) := F.filter (fun I => y ∈ I)
  let L := univ.filter (fun y : Fin q => k ≤ (B y).card)
  let S := univ \ L
  let l (I : Finset (Fin q)) : ℝ := (I ∩ L).card
  let d (I : Finset (Fin q)) : ℝ := 1 - ((c : ℝ)-l I)*z
  let u : ℝ := 1-e*c*z
  have hu : 0 < u := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ (c : ℝ)*z by positivity)]
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs (A : Finset (Fin q)) (ha : A ⊆ S) (y : Fin q) (hy : y ∈ A) :
      (F.filter (fun I => y ∈ I)).card < k := by
    have hn : y ∉ L := (mem_sdiff.mp (ha hy)).2
    exact lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ y,h⟩))
  have hdel (A : Finset (Fin q)) (ha : A ⊆ S) (T : Finset (Finset (Fin q))) (hT : T ⊆ F) :=
    coloring_profile_row_deletion_bound (fun I hi => (hsize I hi).le) hcov hem recW
      (by omega) hz hg he he' hh hfull hmiss hslope A (hs A ha) T hT
  have hp (A) (ha : A ⊆ S) := (hdel A ha F (Subset.refl _)).1
  have hlow (I) : 1-(c : ℝ)*z ≤ d I := by
    unfold d l
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (I ∩ L).card) hz.le]
  have hd (I) : 0 < d I := (sub_pos.mpr hcz).trans_le (hlow I)
  let R (y : Fin q) := (∏ I ∈ B y, d I) * u^(t-(B y).card)
  have hR (y) : 0 < R y := mul_pos (prod_pos fun I _ => hd I) (by positivity)
  let p (y : Fin q) : ℝ := z / R y
  have hprice (y) (hy : y ∈ L) :
      (t : ℝ)*p y ≤ ∑ I ∈ B y, (l I)⁻¹ ∧
      ((t : ℝ)*p y = ∑ I ∈ B y, (l I)⁻¹ → B y = F) := by
    have hsub : B y ⊆ F := filter_subset .. 
    have hle : (B y).card ≤ t := hcard ▸ card_le_card hsub
    have hl (I) (hi : I ∈ B y) : 0 < l I := by
      unfold l
      exact_mod_cast card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_filter.mp hi).2,hy⟩⟩
    have hcI (I) (hi : I ∈ B y) : (I ∩ L).card ≤ c :=
      (card_le_card inter_subset_left).trans (hsize I (hsub hi)).le
    have hb (I) (hi : I ∈ B y) : (t : ℝ)*(l I*z) < k*(d I)^k*u^(t-k) := by
      have hlc : l I ≤ c := by unfold l; exact_mod_cast hcI I hi
      have hdis : d I = 1-((c : ℝ)*z-l I*z) := by unfold d; ring
      rw [hdis]
      exact coloring_profile_lower_endpoint hu (by positivity) hcz (mul_pos (hl I hi) hz).le
        (mul_le_mul_of_nonneg_right hlc hz.le) hkr hstart
    have he (I) (hi : I ∈ B y) : l I*z ≤ d I^t := by
      rcases (hcI I hi).eq_or_lt with h|h
      · simp only [l,d,h,sub_self,zero_mul,sub_zero,one_pow]
        exact hcz.le
      exact hcore _ h
    have h := ColoringLong.price t k (B y) d l (by omega) (mem_filter.mp hy).2 hle
      z u hz hu (fun I _ => hd I) hl hb he
    have heq : (t : ℝ) * p y = (t : ℝ)*z / R y := (mul_div_assoc ..).symm
    rw [heq]
    exact ⟨h.1, fun hh => eq_of_subset_of_card_le hsub ((h.2 hh).trans hcard.symm).ge⟩
  have hcpr (A) (ha : A ⊆ S) (y) (_ : y ∈ L) :
      z * W (A \ (B y).biUnion id) ≤ W A * p y := by
    have hm := (hdel A ha (B y) (filter_subset ..)).2.1
    rw [hcard] at hm
    have hl (I) (hi : I ∈ B y) : d I ≤ 1 - ((A ∩ I).card : ℝ)*z := by
      have hs' : A ∩ I ⊆ I \ L := fun v hv =>
        mem_sdiff.mpr ⟨(mem_inter.mp hv).2,(mem_sdiff.mp (ha (mem_inter.mp hv).1)).2⟩
      have hn : (A ∩ I).card + (I ∩ L).card ≤ c := by
        have hI := hsize I (mem_filter.mp hi).1
        have := card_inter_add_card_sdiff I L
        have := card_le_card hs'
        omega
      have hr : ((A ∩ I).card : ℝ) ≤ (c : ℝ) - l I := by
        apply le_sub_iff_add_le.mpr
        unfold l
        exact_mod_cast hn
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hr hz.le) _
    have hsub : A \ (B y).biUnion id ⊆ S := sdiff_subset.trans ha
    have hq : W (A \ (B y).biUnion id) * R y ≤ W A := by
      unfold R
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (prod_le_prod (fun I _ => (hd I).le) hl) (hp _ hsub).le) (pow_nonneg hu.le _)).trans hm
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ (hR y)]
    linarith only [mul_le_mul_of_nonneg_left hq hz.le]
  have hxL : x ∈ L := mem_filter.mpr ⟨mem_univ _,hx⟩
  by_contra hne
  have hstrict : (t : ℝ) * (∑ y ∈ L, p y) < t := by
    rw [mul_sum]
    refine lt_of_lt_of_le (sum_lt_sum (g := fun y => ∑ I ∈ B y, (l I)⁻¹)
      (fun y hy => (hprice y hy).1)
      ⟨x,hxL,lt_of_le_of_ne (hprice x hxL).1 (fun h => hne ((hprice x hxL).2 h))⟩) ?_
    simpa only [hcard] using ColoringLong.count_prices F L
  have hsum : ∑ y ∈ L, p y < 1 := by
    apply lt_of_mul_lt_mul_left _ ht.le
    simpa using hstrict
  have hcomb := (ColoringLong.add_long recW hz (S := S) (L := L) p
    (fun y _ => (div_pos hz (hR y)).le) hsum.le hp hcpr L (Subset.refl _) S (Subset.refl _)
    disjoint_sdiff_self_right).1
  have heq : S ∪ L = univ := sdiff_union_of_subset (subset_univ _)
  rw [heq] at hcomb
  exact (mul_pos (hp S (Subset.refl _)) (sub_pos.mpr hsum)).not_ge (hcomb.trans hbad)
