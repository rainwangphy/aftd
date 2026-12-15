import AFTD.Prelude

/-!
# lexicographic_valuation_sum_lt

Topic: fair_division   Node: 14d04a0bf7e7

Provenance: helper lemma. arXiv:2612.18859 Proposition 5.3

For any valuation u on m goods and strict total order r satisfying the lexicographic condition that the sum of values of all items below g is strictly less than u(g), any sub-bundle S of items strictly below g has total value strictly less than u(g).
-/

open Classical in
/-- The total value of any subset of goods ranked below g under a lexicographic valuation is strictly less than the value of g. -/
theorem lexicographic_valuation_sum_lt {m : ℕ} (u : Fin m → ℝ)
    (r : Fin m → Fin m → Prop) (hr : IsStrictTotalOrder (Fin m) r)
    (hlex : ∀ g : Fin m, (∑ h : Fin m with r h g, u h) < u g)
    (g : Fin m) (S : Finset (Fin m)) (hS : ∀ h ∈ S, r h g) :
    ∑ h ∈ S, u h < u g := by
  classical
  let P : Fin m → Finset (Fin m) := fun x => Finset.univ.filter (fun h => r h x)
  have hpos_aux : ∀ n, ∀ x : Fin m, (P x).card = n → 0 < u x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      have hbelow : ∀ h ∈ P x, 0 < u h := by
        intro h hh
        have hrhx : r h x := (Finset.mem_filter.mp hh).2
        have hsubset : P h ⊆ P x := by
          intro y hy
          have hryh : r y h := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hr.trans y h x hryh hrhx⟩
        have hhnot : h ∉ P h := by
          simp [P, hr.irrefl h]
        have hssub : P h ⊂ P x := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
          intro heq
          exact hhnot (heq.symm ▸ hh)
        have hcardlt : (P h).card < (P x).card := Finset.card_lt_card hssub
        exact ih (P h).card (by omega) h rfl
      have hnonneg : 0 ≤ ∑ h ∈ P x, u h := by
        exact Finset.sum_nonneg (fun h hh => le_of_lt (hbelow h hh))
      have hxlex : (∑ h ∈ P x, u h) < u x := by
        simpa [P] using hlex x
      exact lt_of_le_of_lt hnonneg hxlex
  have hpos : ∀ x : Fin m, 0 < u x := fun x => hpos_aux (P x).card x rfl
  have hS_subset : S ⊆ P g := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hS h hh⟩
  have hsum_le : (∑ h ∈ S, u h) ≤ ∑ h ∈ P g, u h := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_subset (fun h _ _ => le_of_lt (hpos h))
  calc
    ∑ h ∈ S, u h ≤ ∑ h ∈ P g, u h := hsum_le
    _ < u g := by simpa [P] using hlex g
