import AFTD.Prelude

/-!
# coloring_profile_low_deletion_bound

Topic: information   Node: e0cd65ff3659

Provenance: helper lemma. OP-4255, intermediate alphabet cut law for coloring profiles, motivated by arXiv:2612.29650 §VI. Uses the deletion method of OP-3937.

For a nonnegative deletion recurrence on letter subsets at 0<r<1, suppose every letter in L has a neighborhood of size at most D. Then W(L) is at least (1−r)^|L| times one minus the sum of neighborhood sizes on L times r²/(1−r)^(2D+1), with the entire relative correction inside the parentheses.
-/

namespace AlphD

open Finset
variable {q : ℕ} {N : Fin q → Finset (Fin q)} {W : Finset (Fin q) → ℝ} {r : ℝ}

lemma power_bound (hr : 0 < r) (hr1 : r < 1) (he : W ∅ = 1) (hn : ∀ A, 0 ≤ W A)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
      W (insert x A) = W A - r * W (A \ N x)) (A : Finset (Fin q)) :
    W A ≤ (1-r)^A.card := by
  have ant : ∀ A : Finset (Fin q), ∀ B ⊆ A, W A ≤ W B := by
    intro A
    induction A using Finset.strongInductionOn with
    | _ S ih =>
      intro B hb
      rcases hb.eq_or_ssubset with h | h
      · exact (congrArg W h.symm).le
      obtain ⟨x,hx,hxb⟩ := exists_of_ssubset h
      have hrec := recW (S.erase x) x (notMem_erase _ _)
      rw [insert_erase hx] at hrec
      rw [hrec]
      exact (sub_le_self _ (mul_nonneg hr.le (hn _))).trans <|
        ih _ (erase_ssubset hx) _ (subset_erase.mpr ⟨hb,hxb⟩)
  induction A using Finset.induction_on with
  | empty => simp [he]
  | @insert x S hx ih =>
    rw [recW S x hx,card_insert_of_notMem hx,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hr1.le))
    linarith only [mul_le_mul_of_nonneg_left (ant S (S \ N x) sdiff_subset) hr.le]

lemma cost (hr : 0 < r) (hr1 : r < 1) (he : W ∅ = 1) (hn : ∀ A, 0 ≤ W A)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
      W (insert x A) = W A - r * W (A \ N x))
    (D : ℕ) (A : Finset (Fin q)) (x : Fin q)
    (hD : ∀ y ∈ A, (N y).card ≤ D) (hx : (N x).card ≤ D) :
    W (A \ N x) - W A ≤ (N x).card * (r * ((1-r)^A.card / (1-r)^(2*D))) := by
  let C := A \ N x
  have hpos : 0 < 1-r := sub_pos.mpr hr1
  have hle : 1-r ≤ 1 := sub_le_self _ hr.le
  have hstep (B : Finset (Fin q)) (hb : C ⊆ B) (y : Fin q) (hy : y ∈ A) :
      W (B \ N y) ≤ (1-r)^A.card / (1-r)^(2*D) := by
    have hs : A.card ≤ (B \ N y).card + 2*D := by
      have h₁ : C.card + (A ∩ N x).card = A.card := card_sdiff_add_card_inter _ _
      have h₂ := card_sdiff_add_card_inter B (N y)
      have h₃ : (A ∩ N x).card ≤ D := (card_le_card inter_subset_right).trans hx
      have h₄ : (B ∩ N y).card ≤ D := (card_le_card inter_subset_right).trans (hD y hy)
      have h₅ := card_le_card hb
      omega
    refine (power_bound hr hr1 he hn recW _).trans ?_
    rw [le_div_iff₀ (pow_pos hpos _),← pow_add]
    exact pow_le_pow_of_le_one hpos.le hle hs
  have aux (E : Finset (Fin q)) (hE : E ⊆ A ∩ N x) :
      W C - W (C ∪ E) ≤ E.card * (r * ((1-r)^A.card / (1-r)^(2*D))) := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert y S hy ih =>
      have hys := mem_inter.mp (hE (mem_insert_self y S))
      have hyc : y ∉ C := fun h => (mem_sdiff.mp h).2 hys.2
      have hype : y ∉ C ∪ S := by simp [hyc,hy]
      have hbound := mul_le_mul_of_nonneg_left
        (hstep (C ∪ S) subset_union_left y hys.1) hr.le
      rw [union_insert,recW _ _ hype,card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one]
      linarith only [hbound,ih ((subset_insert y S).trans hE)]
  have h := aux (A ∩ N x) (Subset.refl _)
  dsimp only [C] at h
  rw [sdiff_union_inter] at h
  exact h.trans <| mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)

end AlphD

theorem coloring_profile_low_deletion_bound {q : ℕ} (L : Finset (Fin q))
    (N : Fin q → Finset (Fin q)) (W : Finset (Fin q) → ℝ) (r : ℝ) (hr : 0 < r)
    (hr1 : r < 1) (he : W ∅ = 1) (hn : ∀ A, 0 ≤ W A)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
      W (insert x A) = W A - r * W (A \ N x))
    (D : ℕ) (hD : ∀ x ∈ L, (N x).card ≤ D) :
    (1-r)^L.card * (1 - ((∑ x ∈ L, (N x).card : ℕ) : ℝ) * r^2 / (1-r)^(2*D+1)) ≤
      W L := by
  have hp := sub_pos.mpr hr1
  induction L using Finset.induction_on with
  | empty => simp [he]
  | @insert x A hx ih =>
    have hA := fun y (hy : y ∈ A) => hD y (Finset.mem_insert_of_mem hy)
    have hcost := AlphD.cost hr hr1 he hn recW D A x hA (hD x (Finset.mem_insert_self _ _))
    rw [Finset.card_insert_of_notMem hx,pow_succ,Finset.sum_insert hx,Nat.cast_add,recW A x hx]
    have hcur := mul_le_mul_of_nonneg_left (ih hA) hp.le
    refine le_trans (b := (1-r) * W A -
        r * ((N x).card * (r * ((1-r)^A.card / (1-r)^(2*D))))) ?_ ?_
    · refine le_trans ?_ (sub_le_sub hcur (le_refl _))
      apply le_of_eq
      rw [pow_succ _ (2*D)]
      field_simp
      <;> ring
    · linarith only [mul_le_mul_of_nonneg_left hcost hr.le]
