import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GoodsCountsEfxPo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# goods_counts_efx_po_one_type

Topic: fair_division   Node: 533065071fa8

Provenance: formalization of a published result. Source: arXiv:2612.48002 §8, observation on balanced counts for identical goods. Each agent has a constant positive row and so can treat every good as low.

For every n : ℕ with 0 < n, every m : Fin 1 → ℕ and v : Fin n → Fin 1 → ℚ with ∀ i, 0 < v i 0, goods_counts_efx_po m v holds for the count matrix sending (i,j) to m 0 / n + (if i.val < m 0 % n then 1 else 0), using natural division and remainder.
-/

theorem goods_counts_efx_po_one_type {n : ℕ} (hn : 0 < n) (m : Fin 1 → ℕ)
    (v : Fin n → Fin 1 → ℚ) (hv : ∀ i, 0 < v i 0) :
    goods_counts_efx_po m v (fun i _ => m 0 / n + if i.val < m 0 % n then 1 else 0) := by
  let q := m 0 / n
  let r : Fin n := ⟨m 0 % n, Nat.mod_lt _ hn⟩
  let x := fun (i : Fin n) (_ : Fin 1) => q + if i < r then 1 else 0
  have total : ∑ i, x i 0 = m 0 := by
    have extra : (∑ i : Fin n, if i < r then 1 else 0 : ℕ) = r.val := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have filt : Finset.univ.filter (fun i => i < r) = Finset.Iio r := by ext; simp
      rw [filt, Fin.card_Iio]
    simp only [x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, extra]
    exact Nat.div_add_mod (m 0) n
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j
    exact total
  · intro i a _ j _
    fin_cases j
    simp only [Fin.sum_univ_one]
    rw [sub_le_iff_le_add]
    have close : x a 0 ≤ x i 0 + 1 := by unfold x; split_ifs <;> omega
    have h := mul_le_mul_of_nonneg_left (show (x a 0 : ℚ) ≤ (x i 0 : ℚ) + 1 by exact_mod_cast close)
      (hv i).le
    rw [mul_add, mul_one] at h
    exact h
  · rintro ⟨y,sy,h,⟨i,hi⟩⟩
    have weak (a : Fin n) : x a 0 ≤ y a 0 := by
      have ha := h a
      simp only [Fin.sum_univ_one, mul_le_mul_iff_right₀ (hv a)] at ha
      exact_mod_cast ha
    have strict : x i 0 < y i 0 := by
      simp only [Fin.sum_univ_one, mul_lt_mul_iff_right₀ (hv i)] at hi
      exact_mod_cast hi
    have diff : (∑ a, x a 0) < ∑ a, y a 0 :=
      Finset.sum_lt_sum (fun a _ => weak a) ⟨i, Finset.mem_univ _, strict⟩
    rw [total, sy 0] at diff
    exact lt_irrefl _ diff
