import AFTD.Prelude

/-!
# balanced_chain_project_ranks

Topic: combinatorics   Node: 07a7a7541d70

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

If a monotone sequence of sets has cardinalities i for i from zero through n and contains b distinct designated labels at the end, a monotone choice of times at most n realizes every number of designated labels from zero through b.
-/

open Finset in

theorem balanced_chain_project_ranks {α : Type} [DecidableEq α] (A : ℕ → Finset α)
    (n b : ℕ) (r : ℕ → α) (hr : Set.InjOn r ↑(Finset.range b)) (hm : Monotone A)
    (hc : ∀ i, i ≤ n → (A i).card = i) (he : ∀ j < b, r j ∈ A n) :
    ∃ t : ℕ → ℕ, Monotone t ∧ (∀ i, t i ≤ n) ∧
      ∀ i, i ≤ b → ((Finset.range b).filter (fun j => r j ∈ A (t i))).card = i := by
  classical
  let P := fun k : ℕ => (range b).filter fun j => r j ∈ A k
  have start : (P 0).card = 0 := by
    have e : A 0 = ∅ := card_eq_zero.mp (hc 0 (Nat.zero_le _))
    simp [P,e]
  have finish : (P n).card = b := by
    have e : P n = range b := filter_true_of_mem fun j hj => he j (mem_range.mp hj)
    rw [e, card_range]
  have inc (k : ℕ) (hk : k < n) : (P (k+1)).card ≤ (P k).card+1 := by
    have sub : P k ⊆ P (k+1) := by
      intro j hj
      obtain ⟨hjb,hjA⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hjb,hm (Nat.le_succ _) hjA⟩
    have one : (A (k+1) \ A k).card ≤ 1 := by
      have h := card_sdiff_add_card_eq_card (show A k ⊆ A (k+1) from hm (Nat.le_succ _))
      rw [hc (k+1) hk, hc k hk.le] at h
      omega
    have fresh (j : ℕ) (hj : j ∈ P (k+1) \ P k) :
        j ∈ range b ∧ r j ∈ A (k+1) \ A k := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hj
      obtain ⟨hjb,hjA⟩ := mem_filter.mp h
      exact ⟨hjb,mem_sdiff.mpr ⟨hjA,fun old => h' (mem_filter.mpr ⟨hjb,old⟩)⟩⟩
    have few : (P (k+1) \ P k).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro j l hj hl
      obtain ⟨jb,ej⟩ := fresh j hj
      obtain ⟨lb,el⟩ := fresh l hl
      exact hr jb lb (card_le_one_iff.mp one ej el)
    have := card_sdiff_add_card_eq_card sub
    omega
  -- The first time the projected count reaches each requested rank.
  have existsTime (i : ℕ) : ∃ k, k ≤ n ∧ min i b ≤ (P k).card :=
    ⟨n, le_rfl, (min_le_right i b).trans_eq finish.symm⟩
  let t := fun i => Nat.find (existsTime i)
  have hits (i : ℕ) : t i ≤ n ∧ min i b ≤ (P (t i)).card := Nat.find_spec (existsTime i)
  refine ⟨t, ?_, fun i => (hits i).1, ?_⟩
  · intro i j hij
    exact Nat.find_min' (existsTime i) ⟨(hits j).1, (min_le_min_right b hij).trans (hits j).2⟩
  · intro i hi
    change (P (t i)).card = i
    obtain ⟨tn,lo⟩ := hits i
    rw [min_eq_left hi] at lo
    by_cases h : t i = 0
    · rw [h, start] at lo ⊢
      omega
    · have prev : (P (t i-1)).card < i := by
        by_contra! hp
        exact Nat.find_min (existsTime i) (show t i-1 < t i by omega)
          ⟨by omega,(min_le_left i b).trans hp⟩
      have := inc (t i-1) (by omega)
      rw [show t i-1+1 = t i by omega] at this
      omega
