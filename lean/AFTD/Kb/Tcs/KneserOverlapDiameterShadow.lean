import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapWindow

/-!
# kneser_overlap_diameter_shadow

Topic: combinatorics   Node: 74d18dd7ca69

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

Let U be a finite set of natural numbers and j,d natural numbers with j+d≤|U|. Suppose X consists of j-subsets of U with |B∖A|≤d for each A,B in X. If a finite family Y contains every d-subset of U disjoint from some member of X, then |X|≤|Y|.
-/

open Finset in
theorem kneser_overlap_diameter_shadow (U : Finset ℕ) {j d : ℕ} (hd : j+d ≤ U.card)
    (X Y : Finset (Finset ℕ)) (hx : X ⊆ U.powersetCard j)
    (hy : ∀ A ∈ X, ∀ T ∈ U.powersetCard d, Disjoint A T → T ∈ Y)
    (diam : ∀ A ∈ X, ∀ B ∈ X, (B \ A).card ≤ d) :
    X.card ≤ Y.card := by
  classical
  let L : (↥X → ℚ) →ₗ[ℚ] (↥Y → ℚ) :=
    { toFun := fun f T => ∑ A : ↥X, if Disjoint A.val T.val then f A else 0
      map_add' := by
        intro f g
        ext T
        simp [ite_add_ite,← sum_add_distrib]
      map_smul' := by
        intro c f
        ext T
        simp [mul_sum,mul_ite] }
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro f hf
    have eq (T) (ht : T ∈ U.powersetCard d) :
        (∑ A : ↥X, if Disjoint A.val T then f A else 0) = 0 := by
      by_cases h : T ∈ Y
      · exact congrFun hf ⟨T,h⟩
      exact sum_eq_zero fun A _ => if_neg (fun q => h (hy _ A.property T ht q))
    ext B
    let dist (A : ↥X) := (B.val \ A.val).card
    let W (i : ℕ) := ∑ A ∈ univ.filter (fun A : ↥X => dist A = i), f A
    let coeff (i x : ℕ) : ℚ := ↑(x.choose i * (U.card-j-x).choose (d-i))
    have bb := mem_powersetCard.mp (hx B.property)
    have tri (i : ℕ) (hi : i ≤ d) :
        (∑ t ∈ range (d+1), coeff i t * W t) = 0 := by
      let G := (U.powersetCard d).filter fun T => (T ∩ B.val).card = i
      have count (A : ↥X) :
          ((G.filter fun T => Disjoint A.val T).card : ℚ) = coeff i (dist A) := by
        have ab := mem_powersetCard.mp (hx A.property)
        have ss : B.val \ A.val ⊆ U \ A.val := sdiff_subset_sdiff bb.1 Subset.rfl
        have same : (G.filter fun T => Disjoint A.val T) =
            (((U \ A.val).powersetCard d).filter fun T => (T ∩ (B.val \ A.val)).card ∈ ({i} : Finset ℕ)) := by
          ext T
          simp only [G,mem_filter,mem_powersetCard,mem_singleton]
          have fix (q : Disjoint A.val T) : T ∩ (B.val \ A.val) = T ∩ B.val := by
            ext a
            simp only [mem_inter,mem_sdiff]
            exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_right.mp q h.1⟩⟩
          constructor
          · rintro ⟨⟨⟨tu,c⟩,e⟩,q⟩
            exact ⟨⟨fun _ h => mem_sdiff.mpr ⟨tu h,disjoint_right.mp q h⟩,c⟩,
              by rw [fix q,e]⟩
          · rintro ⟨⟨tu,c⟩,e⟩
            have q := show Disjoint A.val T from
              disjoint_right.mpr (fun _ h => (mem_sdiff.mp (tu h)).2)
            rw [fix q] at e
            exact ⟨⟨⟨tu.trans sdiff_subset,c⟩,e⟩,q⟩
        rw [same,kneser_overlap_window _ _ _ ss _
          (fun t ht => by rw [mem_singleton.mp ht]; exact hi),sum_singleton,
          card_sdiff_of_subset ab.1,ab.2]
      have swap : (∑ A : ↥X, coeff i (dist A) * f A) = 0 := by
        calc
          _ = ∑ A : ↥X, ∑ T ∈ G, if Disjoint A.val T then f A else 0 := by
            apply sum_congr rfl
            intro A _
            rw [← count,← sum_filter,sum_const,nsmul_eq_mul]
          _ = 0 := by
            rw [sum_comm]
            exact sum_eq_zero fun T ht => eq T (mem_filter.mp ht).1
      unfold W
      simp only [mul_sum,sum_filter,mul_ite,mul_zero]
      rw [sum_comm]
      refine Eq.trans (sum_congr rfl fun A _ => ?_) swap
      have h := diam _ A.property _ B.property
      have inside : dist A ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le h)
      simp [inside]
    have vanish (i : ℕ) (hi : i ≤ d) : W i = 0 := by
      generalize he : d-i = a
      induction a using Nat.strong_induction_on generalizing i with
      | h a ih =>
        have v := tri i hi
        rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))] at v
        · have pos : 0 < coeff i i := by
            have : 0 < (U.card-j-i).choose (d-i) := Nat.choose_pos (by omega)
            simp [coeff,this]
          exact (mul_eq_zero.mp v).resolve_left pos.ne'
        intro t ht ne
        have := mem_range.mp ht
        rcases lt_or_gt_of_ne ne with le|gt
        · simp [coeff,Nat.choose_eq_zero_of_lt le]
        rw [ih (d-t) (by omega) t (by omega) rfl,mul_zero]
    have alone : univ.filter (fun A : ↥X => dist A = 0) = {B} := by
      ext A
      simp only [mem_filter,mem_univ,true_and,mem_singleton,dist,card_eq_zero,sdiff_eq_empty_iff_subset]
      have aa := mem_powersetCard.mp (hx A.property)
      exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by omega)).symm,
        by rintro rfl; exact Subset.rfl⟩
    have ans := vanish 0 (Nat.zero_le _)
    unfold W at ans
    rw [alone,sum_singleton] at ans
    exact ans
  simpa using LinearMap.finrank_le_finrank_of_injective inj
