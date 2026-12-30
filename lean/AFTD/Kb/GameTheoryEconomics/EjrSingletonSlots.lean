import AFTD.Prelude

/-!
# ejr_singleton_slots

Topic: social_choice   Node: ecc59ee307cb

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. All-prefix EJR rankings via nested individual supplements and disjoint common approvals. Compare arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3.

For any voter's ballot and nested public sets indexed by k, one may choose nested ballot prefixes of size at least min(floor(k/n), ballot size) with cost outside the public set at most the positive part of floor(k/n) minus public approvals.
-/

open Finset

theorem ejr_singleton_slots {m : ℕ} (n : ℕ) (M : ℕ → Finset (Fin m))
    (A : Finset (Fin m)) (mon : Monotone M) :
    ∃ D : ℕ → Finset (Fin m), Monotone D ∧ ∀ k, k ≤ m → D k ⊆ A ∧
      min (k/n) A.card ≤ (D k).card ∧
      (D k \ M k).card ≤ k/n - (A ∩ M k).card := by
  classical
  have later (c : Fin m) : ∃ t : ℕ, (c ∈ A ∧ (c ∈ M t ∨ m < t)) ∨ m+1 < t :=
    ⟨m+2,Or.inr (by omega)⟩
  let due (c : Fin m) := Nat.find (later c)
  let π := Tuple.sort due
  let cut (r : ℕ) := univ.filter fun c => (π.symm c).val < r
  have num (r : ℕ) (hr : r ≤ m) : (cut r).card = r := by
    calc
      _ = (univ.filter fun j : Fin m => j.val < r).card :=
        Finset.card_equiv π.symm (fun c => by simp [cut])
      _ = r := by rw [Fin.card_filter_val_lt,min_eq_right hr]
  have before (b c : Fin m) (h : due b < due c) : (π.symm b).val < (π.symm c).val := by
    by_contra! rev
    have e : (due ∘ π) (π.symm c) ≤ (due ∘ π) (π.symm b) :=
      Tuple.monotone_sort due (show π.symm c ≤ π.symm b from rev)
    exact h.not_ge (by simpa using e)
  let D (k : ℕ) := cut (min (k/n) A.card)
  refine ⟨D,?_,?_⟩
  · intro j k hj c hc
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hc).2
      (min_le_min (Nat.div_le_div_right hj) le_rfl)⟩
  intro k hk
  have am : A.card ≤ m := by simpa using card_le_univ A
  have count : (D k).card = min (k/n) A.card := num _ ((min_le_right _ _).trans am)
  have sub : D k ⊆ A := by
    intro c hc
    have small : (π.symm c).val < A.card :=
      lt_of_lt_of_le (mem_filter.mp hc).2 (min_le_right _ _)
    by_contra bad
    have late : m+1 < due c := by
      rcases Nat.find_spec (later c) with h|h
      · exact (bad h.1).elim
      exact h
    have all : A ⊆ cut (π.symm c).val := by
      intro b hb
      have early : due b ≤ m+1 :=
        Nat.find_min' (later b) (Or.inl ⟨hb,Or.inr (Nat.lt_succ_self m)⟩)
      exact mem_filter.mpr ⟨mem_univ _,before b c (early.trans_lt late)⟩
    have e := card_le_card all
    rw [num _ (π.symm c).isLt.le] at e
    exact small.not_ge e
  refine ⟨sub,count.ge,?_⟩
  by_cases yes : D k ⊆ M k
  · rw [sdiff_eq_empty_iff_subset.mpr yes,card_empty]
    exact Nat.zero_le _
  obtain ⟨c,hc,miss⟩ := not_subset.mp yes
  have late : k < due c := by
    by_contra! e
    rcases Nat.find_spec (later c) with ⟨_,h|h⟩|h
    · exact miss (mon e h)
    · exact h.not_ge (e.trans hk)
    · exact h.not_ge (e.trans (hk.trans (Nat.le_succ m)))
  have all : A ∩ M k ⊆ D k ∩ M k := by
    intro b hb
    obtain ⟨ab,mb⟩ := mem_inter.mp hb
    have early : due b ≤ k := Nat.find_min' (later b) (Or.inl ⟨ab,Or.inl mb⟩)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (before b c (early.trans_lt late)).trans (mem_filter.mp hc).2⟩,mb⟩
  have h1 := card_le_card all
  have h2 : (D k \ M k).card + (D k ∩ M k).card = (D k).card :=
    card_sdiff_add_card_inter _ _
  omega
