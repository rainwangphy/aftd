import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_splice_indices

Topic: combinatorics   Node: 44106141904e

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

Given r ≥ 2, an increasing selection of n out of m indices, one ambient index and an excluded residue, insert rt copies of the ambient index into both lists. A monotone surjection to the old ambient list and an increasing selection in the enlarged list then preserve the old selected residues or land at the site with a nonexcluded residue, outside at most t erasures.
-/

set_option maxHeartbeats 1200000

/-- Given r ≥ 2, an increasing selection of n out of m indices, one ambient index and an excluded residue, insert rt copies of the ambient index into both lists. A monotone surjection to the old ambient list and an increasing selection in the enlarged list then preserve the old selected residues or land at the site with a nonexcluded residue, outside at most t erasures. -/
theorem alternating_tverberg_splice_indices
    {n m r t : ℕ} (hr : 2 ≤ r) (f : Fin n ↪o Fin m)
    (site : Fin m) (excluded : Fin r) :
    ∃ (π : Fin (m+r*t) → Fin m) (g : Fin (n+r*t) ↪o Fin (m+r*t))
      (Y : Finset (Fin (n+r*t))),
      Monotone π ∧ Function.Surjective π ∧ Y.card ≤ t ∧
      ∀ j, j ∉ Y →
        (∃ i, π (g j) = f i ∧ j.val % r = i.val % r) ∨
        (π (g j) = site ∧ j.val % r ≠ excluded.val) := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => f i < site)
  let cut := S.card
  have hcut : cut ≤ n := by
    simpa only [cut, Fintype.card_fin] using
      (Finset.card_le_univ S)
  have hbefore (i : Fin n) : i.val < cut ↔ (f i).val < site.val := by
    constructor
    · intro hi
      by_contra h
      have hsub : S ⊆ Finset.Iio i := by
        intro k hk
        apply Finset.mem_Iio.mpr
        by_contra hki
        have hm := f.monotone (le_of_not_gt hki)
        exact h (Fin.lt_def.mp (lt_of_le_of_lt hm (Finset.mem_filter.mp hk).2))
      have hh : cut ≤ i.val := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
      exact hi.not_ge hh
    · intro hi
      have hsub : Finset.Iic i ⊆ S := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (f.monotone (Finset.mem_Iic.mp hk)) (Fin.lt_def.mpr hi)⟩
      have hh := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hh
      exact hh
  let π : Fin (m+r*t) → Fin m := fun j =>
    ⟨if j.val < site.val then j.val else max site.val (j.val - r*t),
      by split <;> omega⟩
  have hmono : Monotone π := by
    intro i j hij
    rw [Fin.le_def] at hij ⊢
    dsimp only [π]
    split_ifs <;> omega
  have hsurj : Function.Surjective π := by
    intro k
    let j : Fin (m+r*t) :=
      ⟨if k.val < site.val then k.val else k.val + r*t, by split <;> omega⟩
    refine ⟨j, Fin.ext ?_⟩
    dsimp only [π, j]
    split_ifs <;> omega
  let G : Fin (n+r*t) → Fin (m+r*t) := fun j =>
    if h₁ : j.val < cut then
      ⟨(f ⟨j.val, by omega⟩).val, Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right m _)⟩
    else if h₂ : j.val < cut + r*t then
      ⟨site.val + (j.val - cut), by omega⟩
    else
      ⟨(f ⟨j.val - r*t, by omega⟩).val + r*t, Nat.add_lt_add_right (Fin.isLt _) _⟩
  have hG (j : Fin (n+r*t)) :
      (∃ i : Fin n, j.val = i.val ∧ (f i).val < site.val ∧ (G j).val = (f i).val) ∨
      (cut ≤ j.val ∧ j.val < cut + r*t ∧ (G j).val = site.val + (j.val - cut)) ∨
      (∃ i : Fin n, j.val = i.val + r*t ∧ site.val ≤ (f i).val ∧
          (G j).val = (f i).val + r*t) := by
    by_cases h₁ : j.val < cut
    · let i : Fin n := ⟨j.val, by omega⟩
      exact .inl ⟨i, rfl, (hbefore i).mp h₁, by simp only [G, dif_pos h₁, i]⟩
    by_cases h₂ : j.val < cut + r*t
    · exact .inr (.inl ⟨le_of_not_gt h₁, h₂, by simp only [G, dif_neg h₁, dif_pos h₂]⟩)
    · let i : Fin n := ⟨j.val - r*t, by omega⟩
      have hi : ¬ i.val < cut := by dsimp only [i]; omega
      exact .inr (.inr ⟨i, by dsimp only [i]; omega,
        le_of_not_gt (mt (hbefore i).mpr hi), by simp only [G, dif_neg h₁, dif_neg h₂, i]⟩)
  have hg : StrictMono G := by
    intro a b hab
    rw [Fin.lt_def] at hab ⊢
    rcases hG a with ⟨i, hai, hfi, hga⟩ | ⟨ha₁, ha₂, hga⟩ | ⟨i, hai, hfi, hga⟩
    · rcases hG b with ⟨k, hbk, hfk, hgb⟩ | ⟨hb₁, hb₂, hgb⟩ | ⟨k, hbk, hfk, hgb⟩
      · rw [hga, hgb]
        exact Fin.lt_def.mp (f.strictMono (Fin.lt_def.mpr (by omega)))
      · omega
      · omega
    · rcases hG b with ⟨k, hbk, hfk, hgb⟩ | ⟨hb₁, hb₂, hgb⟩ | ⟨k, hbk, hfk, hgb⟩
      · have := (hbefore k).mpr hfk
        omega
      · omega
      · omega
    · have hci : ¬ i.val < cut := mt (hbefore i).mp (not_lt.mpr hfi)
      rcases hG b with ⟨k, hbk, hfk, hgb⟩ | ⟨hb₁, hb₂, hgb⟩ | ⟨k, hbk, hfk, hgb⟩
      · have := (hbefore k).mpr hfk
        omega
      · omega
      · rw [hga, hgb]
        exact Nat.add_lt_add_right (Fin.lt_def.mp (f.strictMono (Fin.lt_def.mpr (by omega)))) _
  let Y : Finset (Fin (n+r*t)) := Finset.univ.filter fun j =>
    cut ≤ j.val ∧ j.val < cut + r*t ∧ j.val % r = excluded.val
  have hY : Y.card ≤ t := by
    refine le_trans ?_ (Finset.card_range t).le
    refine Finset.card_le_card_of_injOn (fun j : Fin (n+r*t) => (j.val - cut) / r) ?_ ?_
    · intro j hj
      obtain ⟨_, hj₁, hj₂, _⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr
      rw [Nat.mul_comm t r]
      omega
    · intro i hi j hj hij
      change (i.val - cut) / r = (j.val - cut) / r at hij
      obtain ⟨_, hi₁, _, hi₃⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hj₁, _, hj₃⟩ := Finset.mem_filter.mp hj
      have he : Nat.ModEq r i.val j.val := hi₃.trans hj₃.symm
      have hh := Nat.ext_div_modEq hij (Nat.ModEq.sub_right hi₁ hj₁ he)
      exact Fin.ext (by omega)
  refine ⟨π, OrderEmbedding.ofStrictMono G hg, Y, hmono, hsurj, hY, ?_⟩
  intro j hj
  rcases hG j with ⟨i, hji, hfi, hgj⟩ | ⟨hj₁, hj₂, hgj⟩ | ⟨i, hji, hfi, hgj⟩
  · refine .inl ⟨i, ?_, by rw [hji]⟩
    change π (G j) = f i
    apply Fin.ext
    dsimp only [π]
    split <;> omega
  · refine .inr ⟨?_, fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁, hj₂, he⟩)⟩
    change π (G j) = site
    apply Fin.ext
    dsimp only [π]
    split <;> omega
  · refine .inl ⟨i, ?_, by rw [hji, Nat.add_mul_mod_self_left]⟩
    change π (G j) = f i
    apply Fin.ext
    dsimp only [π]
    split <;> omega
