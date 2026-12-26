import AFTD.Prelude

/-!
# balanced_chain_matching_avoid

Topic: combinatorics   Node: 08eef5f1eb99

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Among t-subsets of a universe of at most 8t labels, for t at least two, the fraction containing no complete edge of a matching of m disjoint pairs is at most (127/128)^m.
-/

namespace BalancedChainAvoid

open Finset

variable {α : Type} [DecidableEq α]

-- Swapping a selected label with z gives an injection into the z-fiber.
private lemma promote (F : Finset (Finset α)) (D : Finset α) (z : α) (k : ℕ)
    (sizes : ∀ B ∈ F, (D ∩ B).card = k)
    (closed : ∀ a ∈ D, ∀ B ∈ F, a ∈ B → B.image (Equiv.swap z a) ∈ F) :
    F.card * k ≤ D.card * (F.filter fun B => z ∈ B).card := by
  calc
    _ = ∑ B ∈ F, (D ∩ B).card := by
      rw [sum_congr rfl sizes, sum_const, smul_eq_mul]
    _ ≤ _ := by
      apply sum_card_inter_le
      intro a ha
      apply card_le_card_of_injOn (image (Equiv.swap z a)) _
        (image_injective (Equiv.swap z a).injective).injOn
      intro B hB
      obtain ⟨hF, hb⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨closed a ha B hF hb,
        mem_image.mpr ⟨a,hb,Equiv.swap_apply_right _ _⟩⟩

private def keep (U : Finset α) (P : Finset (Finset α)) (t : ℕ) :=
  (U.powersetCard t).filter fun B => ∀ e ∈ P, ¬e ⊆ B

private lemma one_pair (U : Finset α) (P : Finset (Finset α)) (t : ℕ)
    (ht : 2 ≤ t) (hsize : U.card ≤ 8*t)
    (e : Finset α) (he : e ⊆ U) (hc : e.card = 2)
    (hd : ∀ f ∈ P, Disjoint e f) :
    128 * (keep U (insert e P) t).card ≤ 127 * (keep U P t).card := by
  let F := keep U P t
  have size (B : Finset α) (hB : B ∈ F) : B ⊆ U ∧ B.card = t :=
    mem_powersetCard.mp (mem_filter.mp hB).1
  have closed (z : α) (hz : z ∈ e) (a : α) (B : Finset α) (hB : B ∈ F) (ha : a ∈ B) :
      B.image (Equiv.swap z a) ∈ F := by
    have sub : B.image (Equiv.swap z a) ⊆ insert z B := by
      rw [image_subset_iff]
      intro i hi
      by_cases iz : i = z
      · rw [iz, Equiv.swap_apply_left]
        exact mem_insert_of_mem ha
      by_cases ia : i = a
      · rw [ia, Equiv.swap_apply_right]
        exact mem_insert_self _ _
      rw [Equiv.swap_apply_of_ne_of_ne iz ia]
      exact mem_insert_of_mem hi
    obtain ⟨hu,hc'⟩ := size B hB
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (insert_subset_iff.mpr ⟨he hz,hu⟩), ?_⟩, ?_⟩
    · rw [card_image_of_injective _ (Equiv.swap z a).injective, hc']
    · intro f hf hsub
      apply (mem_filter.mp hB).2 f hf
      intro i hi
      rcases mem_insert.mp (sub (hsub hi)) with h | h
      · exact (disjoint_left.mp (hd f hf) hz (h ▸ hi)).elim
      · exact h
  obtain ⟨x,y,hxy,exy⟩ := card_eq_two.mp hc
  have hx : x ∈ e := by simp [exy]
  have hy : y ∈ e := by simp [exy]
  let X := F.filter fun B => x ∈ B
  let Y := X.filter fun B => y ∈ B
  have first : F.card ≤ 8*X.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    calc
      _ ≤ U.card * X.card := by
        apply promote F U x t
        · intro B hB
          rw [inter_eq_right.mpr (size B hB).1, (size B hB).2]
        · exact fun a _ => closed x hx a
      _ ≤ (8*t)*X.card := Nat.mul_le_mul_right _ hsize
      _ = _ := by ring
  have second : X.card ≤ 16*Y.card := by
    have gain : X.card * (t-1) ≤ (U.erase x).card * Y.card := by
      apply promote X (U.erase x) y (t-1)
      · intro B hB
        obtain ⟨hF,hxB⟩ := mem_filter.mp hB
        rw [erase_inter, inter_eq_right.mpr (size B hF).1, card_erase_of_mem hxB, (size B hF).2]
      · intro a ha B hB haB
        obtain ⟨hF,hxB⟩ := mem_filter.mp hB
        exact mem_filter.mpr ⟨closed y hy a B hF haB,
          mem_image.mpr ⟨x,hxB,Equiv.swap_apply_of_ne_of_ne hxy (mem_erase.mp ha).1.symm⟩⟩
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    calc
      _ ≤ X.card * (2*(t-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (X.card * (t-1)) := by ring
      _ ≤ 2 * ((8*t)*Y.card) := Nat.mul_le_mul_left _ (gain.trans
        (Nat.mul_le_mul_right _ ((card_le_card (erase_subset x U)).trans hsize)))
      _ = _ := by ring
  have yes : Y = F.filter (fun B => e ⊆ B) := by
    ext B
    simp [Y, X, exy, insert_subset_iff, and_assoc]
  have no : keep U (insert e P) t = F.filter (fun B => ¬e ⊆ B) := by
    ext B
    simp [F, keep, and_assoc, and_comm, and_left_comm]
  have split : Y.card + (keep U (insert e P) t).card = F.card := by
    rw [yes,no]
    exact card_filter_add_card_filter_not _
  change 128 * (keep U (insert e P) t).card ≤ 127 * F.card
  omega

end BalancedChainAvoid

open Finset BalancedChainAvoid in

theorem balanced_chain_matching_avoid {α : Type} [DecidableEq α]
    (U : Finset α) (P : Finset (Finset α)) (t : ℕ)
    (ht : 2 ≤ t) (hsize : U.card ≤ 8*t)
    (hp : ∀ e ∈ P, e ⊆ U ∧ e.card = 2)
    (hd : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f) :
    128^P.card * ((U.powersetCard t).filter fun B => ∀ e ∈ P, ¬e ⊆ B).card ≤
      127^P.card * (U.powersetCard t).card := by
  change 128^P.card * (keep U P t).card ≤ _
  induction P using Finset.induction_on with
  | empty => simp [keep]
  | @insert e P hnew ih =>
    have old := ih (fun f hf => hp f (mem_insert_of_mem hf))
      (fun f hf g hg => hd f (mem_insert_of_mem hf) g (mem_insert_of_mem hg))
    obtain ⟨he,hc⟩ := hp e (mem_insert_self _ _)
    have step := one_pair U P t ht hsize e he hc (fun f hf =>
      hd e (mem_insert_self _ _) f (mem_insert_of_mem hf) (by rintro rfl; contradiction))
    rw [card_insert_of_notMem hnew, pow_succ, pow_succ]
    calc
      _ = 128^P.card * (128 * (keep U (insert e P) t).card) := by rw [mul_assoc]
      _ ≤ 128^P.card * (127 * (keep U P t).card) := Nat.mul_le_mul_left _ step
      _ = 127 * (128^P.card * (keep U P t).card) := by ring
      _ ≤ 127 * (127^P.card * (U.powersetCard t).card) := Nat.mul_le_mul_left _ old
      _ = _ := by ring
