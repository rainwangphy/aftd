import AFTD.Prelude

/-!
# prefix_two_sparse_three_mask_obstruction

Topic: combinatorics   Node: 09174b1b0d38

Provenance: helper lemma. OP-4561, IN-3025, Section 6 of https://hexagonmath.org/pdf/2612.08645v1. Tests the proposed renewal step in the reverse subset-bound approach to prefix_two_sparse_star_interval_bounded. See state/campaigns/prefix_two_tools/s3025/three.md. This rules out a cost of one half on complete grids from submodularity alone. It does not refute the signing statement.

On three rows of 8000000 cells there is a monotone submodular real function of subsets with value zero at the empty set for which the mean on independent fair bits minus the mean with one independent fair bit per column copied through all rows is greater than three fifths of the sum of the values on individual rows minus three fifths of the full value. The means use uniform sampling of triples of masks, with only the first mask used in the copied case.
-/

open Finset

private abbrev BfThree (α : Type) := Fin 3 → Finset α

section
variable {α : Type} [Fintype α] [DecidableEq α]

private def bfSlice (A : BfThree α) (S : Finset (Fin 3)) : Finset (Fin 3 × α) :=
  (S ×ˢ univ).filter fun e => e.2 ∈ A e.1

private theorem bfMem (x : Fin 3 × α) (A : BfThree α) (S : Finset (Fin 3)) :
    x ∈ bfSlice A S ↔ x.1 ∈ S ∧ x.2 ∈ A x.1 := by simp [bfSlice]

private theorem bfN (A : BfThree α) (S : Finset (Fin 3)) :
    (bfSlice A S).card = ∑ i ∈ S, (A i).card := by
  unfold bfSlice
  have he : ((S ×ˢ (univ : Finset α)).filter fun e => e.2 ∈ A e.1).card =
      ∑ e ∈ S ×ˢ (univ : Finset α), if e.2 ∈ A e.1 then (1 : ℕ) else 0 := by simp
  rw [he,sum_product]
  simp

private theorem bfM (A : BfThree α) (S : Finset (Fin 3)) :
    (bfSlice A S).image Prod.snd = S.biUnion A := by
  ext x
  simp [mem_image, bfMem]

private def bfEx (X : Finset (Fin 3 × α)) : ℝ :=
  (X.card : ℝ) - min 6000000 ((X.image Prod.snd).card : ℝ)

omit [Fintype α] in
private theorem bfExMono {X Y : Finset (Fin 3 × α)} (h : X ⊆ Y) : bfEx X ≤ bfEx Y := by
  have hb := (card_le_card (show Y.image Prod.snd ⊆ X.image Prod.snd ∪
        (Y \ X).image Prod.snd from by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    by_cases ht : y ∈ X
    · exact mem_union_left _ (mem_image_of_mem _ ht)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hy,ht⟩))))
      |>.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h1 : ((Y.image Prod.snd).card : ℝ) + X.card ≤ (X.image Prod.snd).card + Y.card := by
    have := card_sdiff_add_card_eq_card h
    exact_mod_cast (show (Y.image Prod.snd).card + X.card ≤ (X.image Prod.snd).card + Y.card by omega)
  have h2 : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card h
  unfold bfEx
  rcases le_total ((X.image Prod.snd).card : ℝ) 6000000 with h3|h3
  · rw [min_eq_right h3]
    linarith only [h1, min_le_right (6000000 : ℝ) ((Y.image Prod.snd).card : ℝ)]
  · rw [min_eq_left h3]
    linarith only [h2, min_le_left (6000000 : ℝ) ((Y.image Prod.snd).card : ℝ)]

omit [Fintype α] in
private theorem bfExUncross (X Y : Finset (Fin 3 × α)) :
    bfEx X + bfEx Y ≤ bfEx (X ∩ Y) + bfEx (X ∪ Y) := by
  let M := fun Z : Finset (Fin 3 × α) => ((Z.image Prod.snd).card : ℝ)
  have hX : M (X ∩ Y) ≤ M X := by
    unfold M
    exact_mod_cast card_le_card (image_mono Prod.snd (show X ∩ Y ⊆ X from inter_subset_left))
  have hY : M (X ∩ Y) ≤ M Y := by
    unfold M
    exact_mod_cast card_le_card (image_mono Prod.snd (show X ∩ Y ⊆ Y from inter_subset_right))
  have hcard : M (X ∪ Y) + M (X ∩ Y) ≤ M X + M Y := by
    have hi : (X ∩ Y).image Prod.snd ⊆ X.image Prod.snd ∩ Y.image Prod.snd :=
      subset_inter (image_mono Prod.snd inter_subset_left) (image_mono Prod.snd inter_subset_right)
    unfold M
    rw [image_union]
    exact_mod_cast ((Nat.add_le_add_left (card_le_card hi) _).trans_eq
      (card_union_add_card_inter (X.image Prod.snd) (Y.image Prod.snd)))
  have htot : ((X ∪ Y).card : ℝ) + (X ∩ Y).card = X.card + (Y.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter X Y
  have hmin : min 6000000 (M (X ∩ Y)) + min 6000000 (M (X ∪ Y)) ≤
      min 6000000 (M X) + min 6000000 (M Y) := by
    by_cases hx : 6000000 ≤ M X
    · rw [min_eq_left hx,add_comm]
      exact add_le_add (min_le_left _ _) (min_le_min_left _ hY)
    by_cases hy : 6000000 ≤ M Y
    · rw [min_eq_left hy]
      exact add_le_add (min_le_min_left _ hX) (min_le_left _ _)
    rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy),add_comm]
    exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hcard
  unfold M at hmin
  unfold bfEx
  linarith only [htot, hmin]

private def bfGain (A : BfThree α) (S : Finset (Fin 3)) : ℝ :=
  bfEx (bfSlice A S) - 3000000 * S.card + 3000000

private theorem bfRaw (A : BfThree α) (S : Finset (Fin 3)) :
    bfGain A S = ∑ i ∈ S, (((A i).card : ℝ) - 3000000) -
      min 6000000 ((S.biUnion A).card : ℝ) + 3000000 := by
  simp only [bfGain, bfEx, bfN, bfM, Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

private theorem bfMono (A B : BfThree α) (h : A ≤ B) (S : Finset (Fin 3)) :
    bfGain A S ≤ bfGain B S := by
  have hs : bfSlice A S ⊆ bfSlice B S := by
    simp only [subset_iff,bfMem]
    exact fun x hx => ⟨hx.1, h _ hx.2⟩
  unfold bfGain
  linarith only [bfExMono hs]

private theorem bfUncross (A B : BfThree α) (S T : Finset (Fin 3)) :
    bfGain A S + bfGain B T ≤ bfGain (A ⊓ B) (S ∩ T) + bfGain (A ⊔ B) (S ∪ T) := by
  have hsub : bfSlice A S ∪ bfSlice B T ⊆ bfSlice (A ⊔ B) (S ∪ T) := by
    simp only [subset_iff, mem_union, bfMem, Pi.sup_apply, sup_eq_union]
    grind
  have he : bfSlice A S ∩ bfSlice B T = bfSlice (A ⊓ B) (S ∩ T) := by
    ext x
    simp only [mem_inter, bfMem, Pi.inf_apply, inf_eq_inter]
    tauto
  have hc : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + (T.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter S T
  have hu := bfExUncross (bfSlice A S) (bfSlice B T)
  rw [he] at hu
  unfold bfGain
  linarith only [hc,hu,bfExMono hsub]

end

section BfMaskMoments

open Finset
open scoped BigOperators symmDiff

variable {α : Type} [Fintype α] [DecidableEq α]

private def bfMaskFlip (i : Fin 3) (x : α) (A : BfThree α) : BfThree α :=
  fun k => if k = i then A k ∆ {x} else A k

omit [Fintype α] in
private theorem bfMaskFlipOther (i k : Fin 3) {x y : α} (hy : y ≠ x)
    (A : BfThree α) : y ∈ bfMaskFlip i x A k ↔ y ∈ A k := by
  by_cases hk : k = i <;> simp [bfMaskFlip, hk, mem_symmDiff, hy]

private theorem bfMaskFourZero (i j : Fin 3) (x : α) (g : BfThree α → ℝ)
    (hg : ∀ A, g A + g (bfMaskFlip i x A) + g (bfMaskFlip j x A) +
      g (bfMaskFlip i x (bfMaskFlip j x A)) = 0) :
    (∑ A, g A) = 0 := by
  have hflip (k : Fin 3) (u : BfThree α → ℝ) :
      (∑ A, u (bfMaskFlip k x A)) = ∑ A, u A := by
    have hi : Function.Involutive (bfMaskFlip k x) := by
      intro A
      funext l
      by_cases h : l = k <;> simp [bfMaskFlip, h]
    exact hi.bijective.sum_comp u
  have hboth : (∑ A, g (bfMaskFlip i x (bfMaskFlip j x A))) = ∑ A, g A :=
    (hflip j (fun A => g (bfMaskFlip i x A))).trans (hflip i g)
  have hs : (∑ A, (g A + g (bfMaskFlip i x A) + g (bfMaskFlip j x A) +
      g (bfMaskFlip i x (bfMaskFlip j x A)))) = 0 :=
    sum_eq_zero (fun A _ => hg A)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hboth, hflip i g, hflip j g] at hs
  linarith only [hs]

private def bfMaskBit (F : BfThree α → Finset α) (p : ℝ) (x : α) (A : BfThree α) : ℝ :=
  (if x ∈ F A then (1 : ℝ) else 0) - p

private theorem bfMaskLocalMom (i j : Fin 3) (F : BfThree α → Finset α) (p c : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : c = (Fintype.card α : ℝ) * p)
    (hloc : ∀ x y : α, y ≠ x → ∀ k A, y ∈ F (bfMaskFlip k x A) ↔ y ∈ F A)
    (hbit : ∀ x A, bfMaskBit F p x A + bfMaskBit F p x (bfMaskFlip i x A) +
      bfMaskBit F p x (bfMaskFlip j x A) +
      bfMaskBit F p x (bfMaskFlip i x (bfMaskFlip j x A)) = 0) :
    (∑ A, ((F A).card : ℝ)) = (Fintype.card (BfThree α) : ℝ) * c ∧
    (∑ A, (((F A).card : ℝ) - c)^2) ≤
      (Fintype.card (BfThree α) : ℝ) * Fintype.card α := by
  let f := bfMaskBit F p
  have hcnt (A : BfThree α) : ((F A).card : ℝ) - c = ∑ x, f x A := by
    simp only [f, bfMaskBit, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ,
      filter_mem_eq_of_subset (subset_univ (F A)), hc]
  have hz (x : α) : (∑ A, f x A) = 0 :=
    bfMaskFourZero i j x (f x) (hbit x)
  have hcross (x y : α) (hy : y ≠ x) : (∑ A, f x A * f y A) = 0 := by
    have hfix (k A) : f y (bfMaskFlip k x A) = f y A := by
      simp only [f, bfMaskBit, hloc x y hy k A]
    apply bfMaskFourZero i j x (fun A => f x A * f y A)
    intro A
    simp only [hfix, ← add_mul]
    rw [show f x A + f x (bfMaskFlip i x A) + f x (bfMaskFlip j x A) +
        f x (bfMaskFlip i x (bfMaskFlip j x A)) = 0 from hbit x A, zero_mul]
  have hdiag (x : α) : (∑ A, f x A * f x A) ≤ (Fintype.card (BfThree α) : ℝ) := by
    calc
      _ ≤ ∑ _A : BfThree α, (1 : ℝ) := by
        refine sum_le_sum fun A _ => ?_
        have hp2 := mul_nonneg hp (sub_nonneg.mpr hp')
        by_cases h : x ∈ F A <;> simp only [f, bfMaskBit, h, if_true, if_false] <;>
          nlinarith only [hp, hp', hp2]
      _ = _ := by simp
  constructor
  · have hm : (∑ A, (((F A).card : ℝ) - c)) = 0 := by
      simp_rw [hcnt]
      rw [sum_comm]
      exact sum_eq_zero (fun x _ => hz x)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hm
    exact sub_eq_zero.mp hm
  · simp_rw [hcnt, sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x : α, (Fintype.card (BfThree α) : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_comm, sum_eq_single_of_mem x (mem_univ x)]
        · exact hdiag x
        · exact fun y _ hy => hcross x y hy
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

private theorem bfMaskMom (i : Fin 3) :
    (∑ A : BfThree α, ((A i).card : ℝ)) =
      (Fintype.card (BfThree α) : ℝ) * (Fintype.card α / 2 : ℝ) ∧
    (∑ A : BfThree α, (((A i).card : ℝ) - Fintype.card α / 2)^2) ≤
      (Fintype.card (BfThree α) : ℝ) * Fintype.card α := by
  refine bfMaskLocalMom i i (fun A : BfThree α => A i) (1 / 2) (Fintype.card α / 2)
    (by norm_num) (by norm_num) (by ring) ?_ ?_
  · intro x y hy k A
    exact bfMaskFlipOther k i hy A
  · intro x A
    by_cases hi : x ∈ A i <;> norm_num [bfMaskBit, bfMaskFlip, mem_symmDiff, hi]

private theorem bfUnionMom (i j : Fin 3) (h : i ≠ j) :
    (∑ A : BfThree α, (((A i ∪ A j).card : ℝ) - 3 * Fintype.card α / 4)^2) ≤
      (Fintype.card (BfThree α) : ℝ) * Fintype.card α := by
  refine (bfMaskLocalMom i j (fun A : BfThree α => A i ∪ A j) (3 / 4)
    (3 * Fintype.card α / 4) (by norm_num) (by norm_num) (by ring) ?_ ?_).2
  · intro x y hy k A
    simp only [mem_union, bfMaskFlipOther k i hy A, bfMaskFlipOther k j hy A]
  · intro x A
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;>
      norm_num [bfMaskBit, bfMaskFlip, mem_symmDiff, hi, hj, h, h.symm]

end BfMaskMoments

section
variable {α : Type} [Fintype α] [DecidableEq α]

private def bfJ : Finset (Finset (Fin 3)) := univ.erase ∅

private theorem bfJmem (S : Finset (Fin 3)) : S ∈ bfJ ↔ S.Nonempty := by
  simp [bfJ, nonempty_iff_ne_empty]

private theorem bfJne : bfJ.Nonempty :=
  ⟨univ,(bfJmem _).mpr univ_nonempty⟩

private noncomputable def bfV (A : BfThree α) : ℝ := bfJ.sup' bfJne (bfGain A)

private theorem bfVMax (A : BfThree α) :
    ∃ S : Finset (Fin 3), S.Nonempty ∧ bfV A = bfGain A S := by
  obtain ⟨S,hS,hs⟩ := exists_mem_eq_sup' bfJne (bfGain A)
  exact ⟨S,(bfJmem _).mp hS,hs⟩

private theorem bfVLe (A : BfThree α) (S : Finset (Fin 3)) (hs : S.Nonempty) :
    bfGain A S ≤ bfV A := le_sup' (bfGain A) ((bfJmem _).mpr hs)

private theorem bfVNonneg (A : BfThree α) : 0 ≤ bfV A := by
  refine le_trans ?_ (bfVLe A {0} (singleton_nonempty _))
  rw [bfRaw, sum_singleton, singleton_biUnion]
  linarith only [min_le_right (6000000 : ℝ) ((A 0).card : ℝ)]

private theorem bfVMono {A B : BfThree α} (h : A ≤ B) : bfV A ≤ bfV B := by
  obtain ⟨S,hs,hS⟩ := bfVMax A
  rw [hS]
  exact (bfMono A B h S).trans (bfVLe B S hs)

private theorem bfLarge (A : BfThree α) (S : Finset (Fin 3)) (hs : S.Nonempty)
    (hp : 0 < bfGain A S) :
    3000000 ≤ min 6000000 ((S.biUnion A).card : ℝ) ∧
      (2 ≤ S.card ∨ 6000000 ≤ (S.biUnion A).card) := by
  rw [bfRaw] at hp
  constructor
  · apply le_min (by norm_num)
    by_contra! hn
    obtain ⟨i,hi⟩ := hs
    have hi' : ((A i).card : ℝ) ≤ (S.biUnion A).card := by
      exact_mod_cast card_le_card (subset_biUnion_of_mem A hi)
    have he : ∑ j ∈ S.erase i, (((A j).card : ℝ) - 3000000) ≤ 0 := by
      refine sum_nonpos fun j hj => sub_nonpos.mpr ?_
      have hj' : ((A j).card : ℝ) ≤ (S.biUnion A).card := by
        exact_mod_cast card_le_card (subset_biUnion_of_mem A (mem_of_mem_erase hj))
      exact hj'.trans hn.le
    rw [← add_sum_erase _ _ hi, min_eq_right (hn.le.trans (by norm_num : (3000000:ℝ) ≤ 6000000))] at hp
    linarith only [hp,hi',he]
  · by_cases h : 2 ≤ S.card
    · exact Or.inl h
    right
    have := card_pos.mpr hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    rw [sum_singleton, singleton_biUnion] at hp
    rw [singleton_biUnion]
    by_contra! hn
    rw [min_eq_right (show ((A i).card : ℝ) ≤ 6000000 by exact_mod_cast hn.le)] at hp
    linarith only [hp]

private theorem bfSuper (A B : BfThree α) :
    bfV A + bfV B ≤ bfV (A ⊓ B) + bfV (A ⊔ B) := by
  have h0 := bfVNonneg (A ⊓ B)
  by_cases ha : 0 < bfV A
  case neg => exact add_le_add ((le_of_not_gt ha).trans h0) (bfVMono le_sup_right)
  by_cases hb : 0 < bfV B
  case neg =>
    rw [add_comm (bfV A)]
    exact add_le_add ((le_of_not_gt hb).trans h0) (bfVMono le_sup_left)
  obtain ⟨S,hs,hS⟩ := bfVMax A
  obtain ⟨T,ht,hT⟩ := bfVMax B
  have hU : (S ∪ T).Nonempty := hs.mono subset_union_left
  rw [hS] at ha ⊢
  rw [hT] at hb ⊢
  by_cases he : (S ∩ T).Nonempty
  · exact (bfUncross A B S T).trans (add_le_add (bfVLe _ _ he) (bfVLe _ _ hU))
  have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp he)
  refine (add_le_add h0 (bfVLe (A ⊔ B) _ hU)).trans' ?_
  obtain ⟨ha1,ha2⟩ := bfLarge A S hs ha
  obtain ⟨hb1,hb2⟩ := bfLarge B T ht hb
  have hsum : 9000000 ≤ min 6000000 ((S.biUnion A).card : ℝ) +
      min 6000000 ((T.biUnion B).card : ℝ) := by
    rcases ha2 with ha2|ha2
    · rcases hb2 with hb2|hb2
      · have he3 : (S ∪ T).card ≤ 3 := (card_le_univ _).trans (by simp)
        rw [card_union_of_disjoint hd] at he3
        omega
      · rw [min_eq_left (show (6000000:ℝ) ≤ (T.biUnion B).card by exact_mod_cast hb2)]
        linarith only [ha1]
    · rw [min_eq_left (show (6000000:ℝ) ≤ (S.biUnion A).card by exact_mod_cast ha2)]
      linarith only [hb1]
  rw [bfRaw,bfRaw,bfRaw, sum_union hd, zero_add]
  have inc (X : BfThree α) (R : Finset (Fin 3)) (hX : X ≤ A ⊔ B) :
      (∑ i ∈ R, (((X i).card : ℝ) - 3000000)) ≤
        ∑ i ∈ R, ((((A ⊔ B) i).card : ℝ) - 3000000) := by
    refine sum_le_sum fun i _ => sub_le_sub ?_ le_rfl
    exact_mod_cast card_le_card (hX i)
  linarith only [hsum, inc A S le_sup_left, inc B T le_sup_right,
    min_le_left (6000000:ℝ) (((S ∪ T).biUnion (A ⊔ B)).card : ℝ)]

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

private theorem bfEmpty : bfV (⊥ : BfThree α) = 0 := by
  apply le_antisymm _ (bfVNonneg _)
  obtain ⟨S,hs,hS⟩ := bfVMax (⊥ : BfThree α)
  have hc : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [hS,bfRaw]
  simp only [Pi.bot_apply, bot_eq_empty, card_empty, Nat.cast_zero, sum_const,nsmul_eq_mul]
  have hp : 0 ≤ min 6000000 (((S.biUnion (⊥ : BfThree α)).card) : ℝ) := by positivity
  linarith only [hp,hc]

private theorem bfTop (hc : Fintype.card α = 8000000) :
    bfV (⊤ : BfThree α) ≤ 12000000 := by
  obtain ⟨S,hs,hS⟩ := bfVMax (⊤ : BfThree α)
  have hsize : (S.card : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_univ S).trans (by simp)
  have hu : S.biUnion (⊤ : BfThree α) = univ := by
    obtain ⟨i,hi⟩ := hs
    exact eq_univ_of_forall fun x => mem_biUnion.mpr ⟨i,hi,mem_univ x⟩
  rw [hS,bfRaw,hu]
  norm_num [Pi.top_apply, hc,nsmul_eq_mul]
  linarith only [hsize]

private theorem bfMissing (hc : Fintype.card α = 8000000) (i : Fin 3) :
    7000000 ≤ bfV (fun j => if j = i then (∅ : Finset α) else univ) := by
  let S := (univ : Finset (Fin 3)).erase i
  let A : BfThree α := fun j => if j = i then ∅ else univ
  have hs : S.card = 2 := by simp [S]
  refine (bfVLe A S (card_pos.mp (by omega))).trans' ?_
  rw [bfRaw]
  have hh : ∑ j ∈ S, (((A j).card : ℝ) - 3000000) = ∑ _j ∈ S, (5000000:ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    have h : j ≠ i := (mem_erase.mp hj).1
    norm_num [A,h,hc]
  rw [hh,sum_const,nsmul_eq_mul,hs]
  push_cast
  linarith only [min_le_left (6000000:ℝ) ((S.biUnion A).card : ℝ)]

private theorem bfDiagonal (K : Finset α) :
    2 * (K.card : ℝ) - 6000000 ≤ bfV (fun _ => K) := by
  refine (bfVLe _ univ univ_nonempty).trans' ?_
  rw [bfRaw]
  have hu : (univ : Finset (Fin 3)).biUnion (fun _ => K) = K := by
    ext x
    simp
  rw [hu, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [min_le_right (6000000:ℝ) (K.card : ℝ)]
end


section
variable {α : Type} [Fintype α] [DecidableEq α]

private noncomputable def bfDelta (A : BfThree α) (i : Fin 3) : ℝ :=
  max 0 (((A i).card : ℝ) - 4000000)

private noncomputable def bfGap (A : BfThree α) (i j : Fin 3) : ℝ :=
  if i = j then 0 else max 0 (6000000 - ((A i ∪ A j).card : ℝ))

omit [Fintype α] in
private theorem bfGnn (A : BfThree α) (i j : Fin 3) : 0 ≤ bfGap A i j := by
  unfold bfGap
  split <;> simp

private theorem bfUpper (A : BfThree α) :
    bfV A ≤ ∑ i, bfDelta A i + ∑ i, ∑ j, bfGap A i j := by
  obtain ⟨S,hs,hS⟩ := bfVMax A
  rw [hS,bfRaw]
  have hn (i : Fin 3) : 0 ≤ bfDelta A i := le_max_left _ _
  have hp (i : Fin 3) : ((A i).card : ℝ) - 4000000 ≤ bfDelta A i := le_max_right _ _
  have hw (i : Fin 3) : 0 ≤ ∑ j, bfGap A i j := sum_nonneg fun j _ => bfGnn A i j
  by_cases h : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton, singleton_biUnion]
    have hi := single_le_sum (f := bfDelta A) (fun j _ => hn j) (mem_univ i)
    have hz : 0 ≤ ∑ i, ∑ j, bfGap A i j := sum_nonneg fun j _ => hw j
    rcases le_total (6000000 : ℝ) ((A i).card : ℝ) with hm | hm
    · rw [min_eq_left hm]
      linarith only [hi,hp i,hz]
    · rw [min_eq_right hm]
      linarith only [hi,hn i,hz]
  have hsum : ∑ i ∈ S, (((A i).card : ℝ) - 3000000) ≤ 3000000 + ∑ i, bfDelta A i := by
    calc
      _ ≤ ∑ i ∈ S, (1000000 + bfDelta A i) := by
        refine sum_le_sum fun i _ => ?_
        linarith only [hp i]
      _ ≤ ∑ i, (1000000 + bfDelta A i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => add_nonneg (by norm_num) (hn i))
      _ = _ := by rw [sum_add_distrib]; norm_num
  have hc := card_pos.mpr hs
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have hU : A i ∪ A j ⊆ S.biUnion A := union_subset (subset_biUnion_of_mem A hi)
    (subset_biUnion_of_mem A hj)
  have hU' : ((A i ∪ A j).card : ℝ) ≤ (S.biUnion A).card := by exact_mod_cast card_le_card hU
  have hh : bfGap A i j ≤ ∑ k, ∑ l, bfGap A k l :=
    (single_le_sum (f := bfGap A i) (fun l _ => bfGnn A i l) (mem_univ j)).trans
      (single_le_sum (fun k _ => hw k) (mem_univ i))
  rw [show bfGap A i j = max 0 (6000000 - ((A i ∪ A j).card : ℝ)) from by simp [bfGap,hij]] at hh
  have hg : 6000000 - min 6000000 ((S.biUnion A).card : ℝ) ≤
      max 0 (6000000 - ((A i ∪ A j).card : ℝ)) := by
    rcases le_total (6000000:ℝ) ((S.biUnion A).card : ℝ) with hm|hm
    · rw [min_eq_left hm, sub_self]; exact le_max_left _ _
    · rw [min_eq_right hm]
      exact (sub_le_sub le_rfl hU').trans (le_max_right _ _)
  have hu := hg.trans hh
  linarith only [hsum,hu]

private theorem bfTail {Ω : Type} [Fintype Ω] (v : Ω → ℝ)
    (hv : (∑ x, (v x)^2) ≤ (Fintype.card Ω : ℝ) * 8000000) :
    (∑ x, max 0 (v x)) ≤ (Fintype.card Ω : ℝ) * 10000 := by
  have ht (x : Ω) : 4000 * max 0 (v x) ≤ (v x)^2 + 4000000 := by
    rcases le_total 0 (v x) with h|h
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg (v x - 2000)]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (v x)]
  have hsum := sum_le_sum (s := univ) (fun x _ => ht x)
  rw [← mul_sum, sum_add_distrib, sum_const,card_univ,nsmul_eq_mul] at hsum
  linarith only [hsum,hv,show (0:ℝ) ≤ Fintype.card Ω by positivity]

private theorem bfExpected (hc : Fintype.card α = 8000000) :
    (∑ A : BfThree α, bfV A) ≤ (Fintype.card (BfThree α) : ℝ) * 120000 := by
  let n := (Fintype.card (BfThree α) : ℝ)
  have h1 (i : Fin 3) : (∑ A : BfThree α, bfDelta A i) ≤ n * 10000 := by
    have hv := (bfMaskMom (α := α) i).2
    rw [hc] at hv
    push_cast at hv
    rw [show (8000000:ℝ) / 2 = 4000000 by norm_num] at hv
    exact bfTail (fun A : BfThree α => ((A i).card : ℝ) - 4000000) hv
  have h2 (i j : Fin 3) : (∑ A : BfThree α, bfGap A i j) ≤ n * 10000 := by
    by_cases h : i = j
    · simp only [bfGap,h,if_true,sum_const_zero]
      unfold n
      positivity
    have hv := bfUnionMom (α := α) i j h
    rw [hc] at hv
    push_cast at hv
    rw [show 3 * (8000000:ℝ) / 4 = 6000000 by norm_num] at hv
    simp only [bfGap, if_neg h]
    apply bfTail (fun A : BfThree α => 6000000 - ((A i ∪ A j).card : ℝ))
    simp_rw [show ∀ x : ℝ, (6000000 - x)^2 = (x - 6000000)^2 by intro x; ring]
    exact hv
  have h3 (i : Fin 3) : (∑ A : BfThree α, ∑ j, bfGap A i j) ≤ 3 * (n * 10000) := by
    rw [sum_comm]
    have hh := sum_le_sum (s := univ) (fun j _ => h2 i j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    push_cast at hh
    exact hh
  have hx := sum_le_sum (s := univ) (fun A _ => bfUpper (α := α) A)
  have sw : (∑ A : BfThree α, ∑ i, ∑ j, bfGap A i j) = (∑ i, ∑ A : BfThree α, ∑ j, bfGap A i j) := sum_comm
  rw [sum_add_distrib, sw, sum_comm] at hx
  have hy := sum_le_sum (s := univ) (fun i _ => h1 i)
  have hz := sum_le_sum (s := univ) (fun i _ => h3 i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hy hz
  push_cast at hy hz
  change _ ≤ n * 120000
  linarith only [hx,hy,hz]

private theorem bfCopied (hc : Fintype.card α = 8000000) :
    (Fintype.card (BfThree α) : ℝ) * 2000000 ≤ ∑ A : BfThree α, bfV (fun _ => A 0) := by
  have hv := (bfMaskMom (α := α) 0).1
  rw [hc] at hv
  push_cast at hv
  have hx := sum_le_sum (s := univ) (fun A : BfThree α => fun _ => bfDiagonal (A 0))
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ,nsmul_eq_mul] at hx
  linarith only [hx,hv]
end

theorem prefix_two_sparse_three_mask_obstruction (α : Type) [Fintype α] [DecidableEq α]
    (hc : Fintype.card α = 8000000) :
    ∃ f : (Fin 3 → Finset α) → ℝ, f ⊥ = 0 ∧ Monotone f ∧
      (∀ A B, f (A ⊓ B) + f (A ⊔ B) ≤ f A + f B) ∧
      3 * (Fintype.card (Fin 3 → Finset α) : ℝ) *
          ((∑ i : Fin 3, f (fun j => if j = i then univ else ∅)) - f ⊤) <
        5 * ∑ A : Fin 3 → Finset α, (f A - f (fun _ => A 0)) := by
  let f : BfThree α → ℝ := fun A => bfV (⊤ : BfThree α) - bfV Aᶜ
  refine ⟨f, by simp [f], ?_, ?_, ?_⟩
  · exact fun _ _ h => sub_le_sub le_rfl (bfVMono (compl_le_compl h))
  · intro A B
    simp only [f,compl_inf,compl_sup]
    linarith only [bfSuper Aᶜ Bᶜ]
  · let n := (Fintype.card (BfThree α) : ℝ)
    have hg : ∑ i : Fin 3, bfV (fun j => if j = i then (∅ : Finset α) else univ) ≥
        21000000 := by
      have h := sum_le_sum (s := univ) (fun i _ => bfMissing hc i)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
      push_cast at h
      linarith only [h]
    have hs : (∑ i : Fin 3, f (fun j => if j = i then univ else ∅)) - f ⊤ ≤ 3000000 := by
      have he (i : Fin 3) : ((fun j => if j = i then univ else ∅) : BfThree α)ᶜ =
          fun j => if j = i then ∅ else univ := by
        funext j
        by_cases h : j = i <;> simp [h]
      simp only [f, he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, compl_top, bfEmpty]
      push_cast
      linarith only [hg,bfTop hc]
    have ht : (∑ A : BfThree α, (f A - f (fun _ => A 0))) =
        (∑ A : BfThree α, bfV (fun _ => A 0)) - ∑ A : BfThree α, bfV A := by
      have hinv : Function.Involutive (fun A : BfThree α => Aᶜ) := fun A => compl_compl A
      have hz := hinv.bijective.sum_comp (fun A : BfThree α => bfV (fun _ => A 0) - bfV A)
      rw [← sum_sub_distrib, ← hz]
      refine sum_congr rfl fun A _ => ?_
      change bfV (⊤ : BfThree α) - bfV Aᶜ -
        (bfV (⊤ : BfThree α) - bfV (fun _ => Aᶜ 0)) = _
      ring
    have hn : 0 < n := by unfold n; positivity
    rw [ht]
    change 3 * n * _ < _
    have hi : (∑ A : BfThree α, bfV A) ≤ n * 120000 := bfExpected hc
    have hj : n * 2000000 ≤ ∑ A : BfThree α, bfV (fun _ => A 0) := bfCopied hc
    linarith only [hi,hj,hn,mul_le_mul_of_nonneg_left hs hn.le]
