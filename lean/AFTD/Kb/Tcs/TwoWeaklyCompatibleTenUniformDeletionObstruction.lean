import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenCompatibilityCertificate
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenRegularProjections

/-!
# two_weakly_compatible_ten_uniform_deletion_obstruction

Topic: combinatorics   Node: 0cf21e1ddf63

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79689, 79825 and 79828. Reuses SplitTen from the previous two-deletion obstruction, which had one deletion leaving 80 members. This family loses exactly 24 everywhere, ruling out even the one-step induction starting at ten labels. The counting convention includes the empty split.

There exists a 2-weakly compatible family S of exactly 103 subsets of Fin 10, all omitting 0, with the following uniform projection sizes. After orienting each member away from any surviving label r and deleting any label x other than r, there are exactly 79 distinct members. After deleting any pair x < y with r distinct from both there are at most 59.
-/

namespace SplitRegularTen
open Finset SplitRun
set_option maxHeartbeats 3400000 in
lemma upper : ∀ x y : Fin 10, x < y → (raw.toFinset.image (SplitTen.eraseBits x y)).card ≤ 59 :=
  by decide +kernel


open SplitTen (twice anchor eraseBits side two_image normalize again ref_ne)
lemma double_bound (x y r : Fin 10) (h : x < y) (rx : r ≠ x) (ry : r ≠ y) :
    (fam.image (twice x y r)).card ≤ 59 := by
  have q : (fam.image (twice x y (anchor x y))).card ≤ 59 := by
    have z : fam.image (twice x y (anchor x y)) =
        (raw.toFinset.image (eraseBits x y)).image side := by
      rw [fam,image_image,image_image]
      simp only [Function.comp_def,two_image x y h]
    rw [z]
    exact card_image_le.trans (upper x y h)
  have k (B : Finset (Fin 10)) :
      twice x y r (twice x y (anchor x y) B) = twice x y r B := by
    ext i
    by_cases ix : i = x
    · simp [twice,SplitTen.normalize,ix]
    by_cases iy : i = y
    · simp [twice,SplitTen.normalize,iy]
    by_cases e : anchor x y ∈ B <;> by_cases f : r ∈ B <;>
      simp [twice,SplitTen.normalize,ix,iy,rx,ry,e,f]
  have e : (fam.image (twice x y (anchor x y))).image (twice x y r) =
      fam.image (twice x y r) := by
    rw [image_image]
    simp only [Function.comp_def,k]
  rw [← e]
  exact card_image_le.trans q
lemma le (x r s : Fin 10) (sx : s ≠ x) :
    (fam.image (normalize x s)).card ≤ (fam.image (normalize x r)).card := by
  have eq : (fam.image (normalize x r)).image (normalize x s) = fam.image (normalize x s) := by
    rw [Finset.image_image]
    simp only [Function.comp_def,again x r s sx]
  rw [← eq]
  exact Finset.card_image_le

lemma all_drops (x r : Fin 10) (hr : r ≠ x) :
    (fam.image (normalize x r)).card = 79 := by
  rw [← oneCount x]
  exact le_antisymm (le x _ r hr) (le x _ _ (ref_ne x))


end SplitRegularTen

theorem two_weakly_compatible_ten_uniform_deletion_obstruction :
    ∃ S : Finset (Finset (Fin 10)), S.card = 103 ∧ (∀ B ∈ S, (0 : Fin 10) ∉ B) ∧
      split_sides_two_weakly_compatible S ∧
      (∀ x r : Fin 10, r ≠ x →
        (S.image (fun B => (if r ∈ B then Bᶜ else B).erase x)).card = 79) ∧
      (∀ x y r : Fin 10, x < y → r ≠ x → r ≠ y →
        (S.image (fun B => ((if r ∈ B then Bᶜ else B).erase x).erase y)).card ≤ 59) := by
  exact ⟨SplitRegularTen.fam,SplitRegularTen.size,SplitRegularTen.normed,
    SplitRegularTen.works,SplitRegularTen.all_drops,SplitRegularTen.double_bound⟩
