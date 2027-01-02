import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRateLower
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_extremal_replacement

Topic: combinatorics   Node: bd5ce86070eb

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/extremal-4048.md. Uses the ordered witness reduction of ulam_order_kernel and projection of layouts in ulam_project_layout_link.

Write L(F) for the maximum over sets S of t marks of the number of distinct layouts in F, where two permutations have the same layout if all labels outside S have identical positions. A best family maximizes (t+1)|F|−L(F) among families of permutations on n labels sharing t labels in relative order pairwise. For n≥t≥2, suppose F is best and H is another such pairwise sharing family. If H contains at least twice as many new rows as the number of rows of F lost, then F=H.
-/

set_option maxHeartbeats 1500000
open Finset UBound

namespace UChoice
variable {n t : ℕ}

def Witness (t : ℕ) (F G : Fam n) : Prop :=
  G ⊆ F ∧ ∃ S : Pool n, S.card = t ∧
    ∀ a ∈ G, ∀ b ∈ G, (∀ x ∉ S, pos a x = pos b x) → a = b

noncomputable def occupied (t : ℕ) (F : Fam n) : ℕ := by
  classical
  exact (F.powerset.filter (Witness t F)).sup Finset.card

lemma bound {F G : Fam n} (h : Witness t F G) : G.card ≤ occupied t F := by
  classical
  unfold occupied
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩)

lemma realize (tn : t ≤ n) (F : Fam n) :
    ∃ G, Witness t F G ∧ G.card = occupied t F := by
  classical
  obtain ⟨S, _, st⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by simpa using tn)
  let W := F.powerset.filter (Witness t F)
  have empty : Witness t F ∅ := ⟨empty_subset _, S, st, by simp⟩
  have ne : W.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr empty.1, empty⟩⟩
  obtain ⟨G, hg, high⟩ := W.exists_max_image Finset.card ne
  have good : Witness t F G := (mem_filter.mp hg).2
  refine ⟨G, good, le_antisymm (bound good) ?_⟩
  change W.sup Finset.card ≤ G.card
  exact Finset.sup_le_iff.mpr high

lemma cap (tn : t ≤ n) (F : Fam n) : occupied t F ≤ F.card := by
  obtain ⟨G, good, size⟩ := realize tn F
  rw [← size]
  exact card_le_card good.1

lemma price (tn : t ≤ n) (F H : Fam n) :
    occupied t H ≤ occupied t F + (H \ F).card := by
  classical
  obtain ⟨G, ⟨gh, S, st, inj⟩, size⟩ := realize tn H
  have good : Witness t F (G ∩ F) :=
    ⟨inter_subset_right, S, st, fun a ha b hb =>
      inj a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
  have left := bound good
  have right : (G \ F).card ≤ (H \ F).card :=
    card_le_card (sdiff_subset_sdiff gh (Subset.refl F))
  have total := card_sdiff_add_card_inter G F
  omega

def Best (t : ℕ) (F : Fam n) : Prop :=
  Anti F (n-t) ∧ ∀ H : Fam n, Anti H (n-t) →
    (t+1)*H.card + occupied t F ≤ (t+1)*F.card + occupied t H

lemma exists_best (tn : t ≤ n) : ∃ F : Fam n, Best t F := by
  classical
  let A := (univ : Fam n).powerset.filter (fun F => Anti F (n-t))
  let score (F : Fam n) := (t+1)*F.card - occupied t F
  have mem (F : Fam n) (ha : Anti F (n-t)) : F ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ha⟩
  have ne : A.Nonempty := ⟨∅, mem ∅ (by simp [Anti])⟩
  obtain ⟨F, hf, high⟩ := A.exists_max_image score ne
  refine ⟨F, (mem_filter.mp hf).2, ?_⟩
  intro H ha
  have le := high H (mem H ha)
  have valid (G : Fam n) : occupied t G ≤ (t+1)*G.card :=
    (cap tn G).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have vf := valid F
  have vh := valid H
  unfold score at le
  omega

end UChoice

open UChoice

-- IN-4048, OP-4544. The replacement in peel-4048.md applied at a maximizer.

theorem ulam_extremal_replacement {n t : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (F H : Fam n) (hf : Best t F) (ha : Anti H (n-t))
    (gain : 2 * (F \ H).card ≤ (H \ F).card) : F = H := by
  classical
  have best := hf.2 H ha
  have cost := price tn F H
  have old := card_sdiff_add_card_inter F H
  have new := card_sdiff_add_card_inter H F
  rw [inter_comm] at new
  rw [← old, ← new, Nat.mul_add, Nat.mul_add] at best
  have twice := Nat.mul_le_mul_left (t+1) gain
  rw [Nat.mul_left_comm (t+1) 2] at twice
  have three := Nat.mul_le_mul_right (H \ F).card (show 3 ≤ t+1 by omega)
  have fh : (F \ H).card = 0 := by omega
  have hf' : (H \ F).card = 0 := by omega
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp fh))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hf'))
