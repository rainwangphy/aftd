import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_rank_blocks

Topic: combinatorics   Node: 4a82142dc82a

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Part of the construction of the probability measure in balanced_chain_eight_rank_law.

Let n be positive and even, and s a positive integer. Suppose h nested sets on n sites have even sizes separated by at least n/s from one another and from sizes 0 and n. There is a partition into h+1 consecutive differences of positive even sizes at least n/s. Set k is the union of blocks indexed from 0 through k. Every half-set bisecting the h sets also bisects every block.
-/

open Finset in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_rank_blocks {n s h : ℕ} (np : 0 < n) (ev : n % 2 = 0)
    (A : Fin h → Finset (Fin n)) (mono : Monotone A)
    (side : ∀ j, (A j).card % 2 = 0 ∧ n ≤ s*(A j).card ∧ n ≤ s*(n-(A j).card))
    (gap : ∀ j k, j < k → n ≤ s*((A k).card - (A j).card)) (sp : 0 < s) :
    ∃ (B : Fin (h+1) → Finset (Fin n)) (m : Fin (h+1) → ℕ),
      (↑(univ : Finset (Fin (h+1))) : Set _).PairwiseDisjoint B ∧ univ.biUnion B = univ ∧
      (∀ j, (B j).card = 2*m j ∧ 0 < m j ∧ n ≤ s*(2*m j)) ∧
      (∀ j, ∀ i ∈ B j, ∀ k : Fin h, i ∈ A k ↔ j.val ≤ k.val) ∧
      ∀ Z : Finset (Fin n), 2*Z.card = n → (∀ k, 2*(A k ∩ Z).card = (A k).card) →
        ∀ j, (B j ∩ Z).card = m j := by
  classical
  let T (j : ℕ) : Finset (Fin n) := if hj : j < h then A ⟨j,hj⟩ else univ
  let L : ℕ → Finset (Fin n) := fun j => if j = 0 then ∅ else T (j-1)
  have z : L 0 = ∅ := by simp [L]
  have su (j : ℕ) : L (j+1) = T j := by simp [L]
  have atA (k : Fin h) : L (k.val+1) = A k := by simp [su,T,k.isLt]
  have last : L (h+1) = univ := by simp [su,T]
  have inc : Monotone L := by
    rintro (_|j) (_|k) hj
    · exact le_rfl
    · rw [z]; exact empty_subset _
    · omega
    rw [su,su]
    have jk : j ≤ k := by omega
    by_cases hk : k < h
    · simp only [T,dif_pos hk,dif_pos (lt_of_le_of_lt jk hk)]
      exact mono (show (⟨j,by omega⟩ : Fin h) ≤ ⟨k,hk⟩ from jk)
    simp [T,hk]
  have even (j : ℕ) : (L j).card % 2 = 0 := by
    cases j with
    | zero => simp [z]
    | succ j =>
      rw [su]
      by_cases hj : j < h
      · simp only [T,dif_pos hj]; exact (side _).1
      simpa [T,hj] using ev
  let B (j : Fin (h+1)) := L (j.val+1) \ L j.val
  let m (j : Fin (h+1)) := (B j).card/2
  have count (j : Fin (h+1)) : (B j).card = (L (j.val+1)).card - (L j.val).card :=
    card_sdiff_of_subset (inc (Nat.le_succ _))
  have twice (j : Fin (h+1)) : (B j).card = 2*m j := by
    have := even j.val
    have := even (j.val+1)
    dsimp [m]
    have := count j
    omega
  have apart (j k : Fin (h+1)) (lt : j < k) : Disjoint (B j) (B k) := by
    refine disjoint_left.mpr ?_
    intro i hj hk
    exact (mem_sdiff.mp hk).2 (inc (show j.val+1 ≤ k.val from lt) (mem_sdiff.mp hj).1)
  refine ⟨B,m,?_,?_,?_,?_,?_⟩
  · intro j _ k _ ne
    rcases lt_or_gt_of_ne ne with e|e
    · exact apart _ _ e
    · exact (apart _ _ e).symm
  · apply eq_univ_of_forall
    intro i
    have ex : ∃ j, i ∈ L j := ⟨h+1,by simp [last]⟩
    have lo := Nat.find_spec ex
    have hi := Nat.find_min' ex (show i ∈ L (h+1) by simp [last])
    have pos : 0 < Nat.find ex := by
      by_contra! bad
      rw [show Nat.find ex = 0 by omega,z] at lo
      simp at lo
    let j : Fin (h+1) := ⟨Nat.find ex - 1,by omega⟩
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_sdiff.mpr ⟨?_,?_⟩⟩
    · change i ∈ L (j.val+1)
      rw [show j.val+1 = Nat.find ex by dsimp [j]; omega]
      exact lo
    · exact Nat.find_min ex (show j.val < Nat.find ex by dsimp [j]; omega)
  · intro j
    have low : n ≤ s*(2*m j) := by
      rw [← twice,count,su]
      by_cases je : j.val = 0
      · rw [je,z,card_empty,Nat.sub_zero]
        by_cases hh : 0 < h
        · simp only [T,dif_pos hh]; exact (side _).2.1
        simp only [T,dif_neg hh,card_univ,Fintype.card_fin]
        exact Nat.le_mul_of_pos_left n sp
      let a : Fin h := ⟨j.val-1,by omega⟩
      have eq : L j.val = A a := by
        simpa only [show a.val+1 = j.val by dsimp [a]; omega] using atA a
      rw [eq]
      by_cases hh : j.val < h
      · simp only [T,dif_pos hh]
        exact gap a ⟨j.val,hh⟩ (by show a.val < j.val; dsimp [a]; omega)
      simp only [T,dif_neg hh,card_univ,Fintype.card_fin]
      exact (side a).2.2
    refine ⟨twice j,?_,low⟩
    by_contra! notpos
    simp [Nat.eq_zero_of_le_zero notpos] at low
    omega
  · intro j i hi k
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hi
    rw [← atA k]
    constructor
    · intro hx
      by_contra! e
      exact hn (inc (show k.val+1 ≤ j.val from e) hx)
    · intro e
      exact inc (Nat.succ_le_succ e) hy
  intro Z total good j
  have ok (t : ℕ) : 2*(L t ∩ Z).card = (L t).card := by
    cases t with
    | zero => simp [z]
    | succ t =>
      rw [su]
      by_cases ht : t < h
      · simp only [T,dif_pos ht]; exact good _
      simpa [T,ht] using total
  have eq : B j ∩ Z = (L (j.val+1) ∩ Z) \ (L j.val ∩ Z) := by
    ext i
    simp only [B,mem_sdiff,mem_inter]
    tauto
  rw [eq,card_sdiff_of_subset (inter_subset_inter (inc (Nat.le_succ _)) (Subset.refl Z))]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [Nat.mul_sub,ok,ok,← twice,count]
