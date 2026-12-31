import AFTD.Prelude

/-!
# ejr_batch_sample

Topic: social_choice   Node: 6fd9ffa1af3c

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Average over erasing one demand. A single incidence survives in j−1 erasures and a contact in j−2. Pick an erasure preserving the inequality, then iterate.

S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. Take a nonempty family B of j demands on n voters, with fresh voters outside D and mass a per voter. If no fresh voter belongs to more than two demands, for 1≤k≤j there is a k-subfamily Q with j(j−1)(S(Q)−W(Q)) at least k(j−1)S(B)−k(k−1)W(B).
-/

namespace EJRBatch
open Finset

def twice {n : ℕ} (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) :=
  ∀ i, i ∉ D → (B.filter fun G => i ∈ G).card ≤ 2

def fv {n : ℕ} (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) :=
  B.biUnion fun G => G \ D

def surplus {n : ℕ} (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) (a : ℕ) :=
  ∑ G ∈ B, ((G \ D).card*a - n)

def ovr {n : ℕ} (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) (a : ℕ) :=
  (∑ G ∈ B, (G \ D).card*a) - (fv D B).card*a

variable {n : ℕ} {D : Finset (Fin n)} {B : Finset (Finset (Fin n))}

lemma twice_erase (d : twice D B) (G : Finset (Fin n)) : twice D (B.erase G) := by
  intro i hi
  rw [filter_erase]
  exact card_erase_le.trans (d i hi)

lemma over_points (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) (a : ℕ) :
    ovr D B a =
      ∑ i ∈ univ \ D, ((B.filter fun G => i ∈ G).card - 1)*a := by
  have total : (∑ G ∈ B, (G \ D).card*a) =
      ∑ i ∈ univ \ D, (B.filter fun G => i ∈ G).card*a := by
    calc
      _ = ∑ G ∈ B, ∑ i ∈ univ \ D, if i ∈ G then a else 0 := by
        refine sum_congr rfl fun G _ => ?_
        have e : (univ \ D).filter (fun i => i ∈ G) = G \ D := by
          ext i
          simp [and_comm]
        rw [← sum_filter, e]
        simp [sum_const]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter]
        simp [sum_const]
  have covered : fv D B = (univ \ D).filter
      (fun i => 0 < (B.filter fun G => i ∈ G).card) := by
    ext i
    simp only [fv, mem_biUnion, mem_filter, mem_sdiff, mem_univ, true_and,
      card_pos, Finset.Nonempty]
    constructor
    · rintro ⟨G,hG,hi,hd⟩
      exact ⟨hd,G,hG,hi⟩
    · rintro ⟨hd,G,hG,hi⟩
      exact ⟨G,hG,hi,hd⟩
  have splitCount : (∑ i ∈ univ \ D, (B.filter fun G => i ∈ G).card*a) =
      (fv D B).card*a +
        ∑ i ∈ univ \ D, ((B.filter fun G => i ∈ G).card - 1)*a := by
    have first : (fv D B).card*a =
        ∑ i ∈ univ \ D, if 0 < (B.filter fun G => i ∈ G).card then a else 0 := by
      rw [← sum_filter, ← covered]
      simp [sum_const]
    rw [first, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases (B.filter fun G => i ∈ G).card with
    | zero => simp
    | succ j => simp [Nat.succ_mul, add_comm]
  rw [ovr, total, splitCount, Nat.add_sub_cancel_left]

private lemma eraseContact {α : Type} [DecidableEq α] (a : ℕ) (S T : Finset α)
    (sub : T ⊆ S) (small : T.card ≤ 2) :
    (∑ G ∈ S, ((T.erase G).card - 1)*a) = (S.card - 2)*((T.card - 1)*a) := by
  by_cases two : T.card = 2
  · calc
      _ = ∑ _G ∈ S \ T, a := by
        rw [← filter_notMem_eq_sdiff, sum_filter]
        refine sum_congr rfl fun G _ => ?_
        by_cases h : G ∈ T
        · simp [h, card_erase_of_mem h, two]
        · simp [h,two]
      _ = _ := by simp [sum_const, card_sdiff_of_subset sub, two]
  · have low : T.card - 1 = 0 := by omega
    rw [low, zero_mul, mul_zero]
    refine sum_eq_zero fun G _ => ?_
    have h : (T.erase G).card ≤ T.card := card_erase_le
    rw [show (T.erase G).card - 1 = 0 by omega, zero_mul]

lemma sum_over_erase (d : twice D B) (a : ℕ) :
    (∑ G ∈ B, ovr D (B.erase G) a) = (B.card - 2)*ovr D B a := by
  simp_rw [over_points, filter_erase]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  exact eraseContact a B _ (filter_subset _ _) (d i (mem_sdiff.mp hi).2)

lemma sum_surplus_erase (D : Finset (Fin n)) (a : ℕ) (hb : B.Nonempty) :
    (∑ G ∈ B, surplus D (B.erase G) a) = (B.card - 1)*surplus D B a := by
  have hp := card_pos.mpr hb
  have e : (∑ G ∈ B, surplus D (B.erase G) a) + surplus D B a =
      (B.card - 1)*surplus D B a + surplus D B a := by
    calc
      _ = ∑ G ∈ B, (surplus D (B.erase G) a + ((G \ D).card*a - n)) := by
        simp only [surplus, sum_add_distrib]
      _ = ∑ _G ∈ B, surplus D B a := by
        refine sum_congr rfl fun G hG => ?_
        exact sum_erase_add B (fun X => (X \ D).card*a - n) hG
      _ = B.card*surplus D B a := by simp [sum_const]
      _ = (B.card - 1 + 1)*surplus D B a := by
        rw [show B.card - 1 + 1 = B.card by omega]
      _ = _ := by ring
  exact Nat.add_right_cancel e

-- Multiply the desired comparison for an erasure by the size of B.
-- Its two sides then have the same sum ovr all possible erasures.
private lemma chooseErase (d : twice D B) (hb : B.Nonempty) (a k : ℕ) :
    ∃ G ∈ B,
      (B.card-2)*k*(B.card-1)*surplus D B a +
        B.card*k*(k-1)*ovr D (B.erase G) a ≤
      (B.card-2)*k*(k-1)*ovr D B a +
        B.card*k*(B.card-2)*surplus D (B.erase G) a := by
  by_contra! bad
  have h := sum_lt_sum_of_nonempty hb bad
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    ← mul_sum, sum_over_erase d, sum_surplus_erase D a hb] at h
  exact (ne_of_lt h) (by ring)

private lemma combineStep (j u m k l s w x y p q : ℕ) (hm : 0 < m)
    (first : m*k*u*s + j*k*l*y ≤ m*k*l*w + j*k*m*x)
    (second : k*m*x + u*m*q ≤ k*l*y + u*m*p) :
    k*u*s + j*u*q ≤ k*l*w + j*u*p := by
  apply Nat.le_of_mul_le_mul_left _ hm
  have scaled := Nat.mul_le_mul_left j second
  linarith only [first, scaled]

end EJRBatch

open EJRBatch Finset

theorem ejr_batch_sample {n a k : ℕ} {D : Finset (Fin n)} {B : Finset (Finset (Fin n))}
    (d : twice D B) (pos : 0 < k) (le : k ≤ B.card) :
    ∃ Q ⊆ B, Q.card=k ∧
      k*(B.card-1)*surplus D B a+B.card*(B.card-1)*ovr D Q a ≤
      k*(k-1)*ovr D B a+B.card*(B.card-1)*surplus D Q a := by
  by_cases one : k = 1
  · subst k
    obtain ⟨G,hG,best⟩ := exists_max_image B
      (fun X => (X \ D).card*a - n) (card_pos.mp (by omega))
    refine ⟨{G}, singleton_subset_iff.mpr hG, card_singleton _, ?_⟩
    have upper : surplus D B a ≤ B.card*((G \ D).card*a - n) := by
      calc
        _ ≤ ∑ _X ∈ B, ((G \ D).card*a - n) := sum_le_sum best
        _ = _ := by simp [sum_const]
    have noOverlap : ovr D {G} a = 0 := by simp [ovr, fv]
    have value : surplus D {G} a = (G \ D).card*a - n := by simp [surplus]
    rw [noOverlap, value]
    simp only [one_mul, Nat.sub_self, mul_zero, zero_mul, add_zero, zero_add]
    exact (Nat.mul_le_mul_left (B.card - 1) upper).trans_eq (by ring)
  revert d le
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro d le
    by_cases eq : k = B.card
    · refine ⟨B, Subset.rfl, eq.symm, ?_⟩
      rw [eq]
      exact le_of_eq (add_comm _ _)
    have hb : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨G,hG,first⟩ := EJRBatch.chooseErase d hb a k
    have sz := card_erase_of_mem hG
    obtain ⟨Q,sub,size,second⟩ := ih (B.erase G) (erase_ssubset hG)
      (twice_erase d G) (by omega)
    refine ⟨Q, sub.trans (erase_subset _ _), size, ?_⟩
    rw [sz, show B.card-1-1 = B.card-2 by omega] at second
    exact EJRBatch.combineStep B.card (B.card-1) (B.card-2) k (k-1)
      (surplus D B a) (ovr D B a) (surplus D (B.erase G) a)
      (ovr D (B.erase G) a) (surplus D Q a) (ovr D Q a) (by omega) first second
