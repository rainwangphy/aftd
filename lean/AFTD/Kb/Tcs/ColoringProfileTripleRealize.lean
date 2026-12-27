import AFTD.Prelude

/-!
# coloring_profile_triple_realize

Topic: information   Node: 26b9bf83c85e

Provenance: helper lemma. OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. Nested three-row construction.

For any natural h,a,p,q,r with p,q,r positive, there are three subsets X,Y,Z covering some Fin n, with h letters in all three, a letters in just Y and Z, none in either of the other two pair classes, and p,q,r private letters respectively.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringRealize
open Finset

def block (n b m : ℕ) : Finset (Fin n) :=
  univ.filter fun x => b ≤ x.val ∧ x.val < b+m

lemma mem_block {n b m : ℕ} {x : Fin n} :
    x ∈ block n b m ↔ b ≤ x.val ∧ x.val < b+m := by
  simp [block]

lemma block_card {n b m : ℕ} (h : b+m ≤ n) :
    (block n b m).card = m := by
  let f : Fin m → Fin n := fun x => ⟨b+x.val, by omega⟩
  have inj : Function.Injective f := by
    intro x y e
    have g : b+x.val = b+y.val := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel g)
  have eq : block n b m = univ.image f := by
    ext x
    rw [mem_block, mem_image]
    constructor
    · rintro ⟨hx,hx'⟩
      refine ⟨⟨x.val-b, by omega⟩, mem_univ _, Fin.ext ?_⟩
      change b + (x.val-b) = x.val
      omega
    · rintro ⟨y,_,rfl⟩
      change b ≤ b+y.val ∧ b+y.val < b+m
      omega
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

lemma count {n m : ℕ} {S : Finset (Fin n)} (b : ℕ) (h : b+m ≤ n)
    (e : ∀ x : Fin n, x ∈ S ↔ b ≤ x.val ∧ x.val < b+m) : S.card = m := by
  have he : S = block n b m := Finset.ext fun x => (e x).trans mem_block.symm
  rw [he, block_card h]

end ColoringRealize

set_option maxHeartbeats 700000 in
open ColoringRealize Finset in
theorem coloring_profile_triple_realize (h a p q r : ℕ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    ∃ (n : ℕ) (X Y Z : Finset (Fin n)),
      X ∪ Y ∪ Z = Finset.univ ∧ (X ∩ Y ∩ Z).card = h ∧
      ((Y ∩ Z) \ X).card = a ∧ ((X ∩ Z) \ Y).card = 0 ∧
      ((X ∩ Y) \ Z).card = 0 ∧ (X \ (Y ∪ Z)).card = p ∧
      (Y \ (X ∪ Z)).card = q ∧ (Z \ (X ∪ Y)).card = r := by
  let n := h+a+p+q+r
  let X := block n 0 h ∪ block n (h+a) p
  let Y := block n 0 (h+a) ∪ block n (h+a+p) q
  let Z := block n 0 (h+a) ∪ block n (h+a+p+q) r
  refine ⟨n, X, Y, Z, ?_, ColoringRealize.count 0 (by unfold n; omega) ?_,
    ColoringRealize.count h (by unfold n; omega) ?_,
    ColoringRealize.count 0 (by omega) ?_, ColoringRealize.count 0 (by omega) ?_,
    ColoringRealize.count (h+a) (by unfold n; omega) ?_,
    ColoringRealize.count (h+a+p) (by unfold n; omega) ?_,
    ColoringRealize.count (h+a+p+q) le_rfl ?_⟩
  · ext x
    have hx : x.val < h+a+p+q+r := x.isLt
    simp only [X, Y, Z, mem_union, mem_block, mem_univ, iff_true]
    omega
  all_goals
    intro x
    simp only [X, Y, Z, mem_union, mem_inter, mem_sdiff, mem_block]
    omega
