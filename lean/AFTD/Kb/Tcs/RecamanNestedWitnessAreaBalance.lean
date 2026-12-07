import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_nested_witness_area_balance

Topic: combinatorics   Node: 5aaa5c344724

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

For nested witness windows whose target heights differ by one, the relative area before the inner start plus the relative area after the inner target equals the width of the inner window.
-/

lemma recaman_nested_witness_area_balance_sum_Ico_split
    {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] {M : Type*} [AddCommMonoid M]
    (f : α → M) {a b c : α} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ i ∈ Finset.Ico a b, f i + ∑ i ∈ Finset.Ico b c, f i = ∑ i ∈ Finset.Ico a c, f i := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c), Finset.Ico_union_Ico_eq_Ico h1 h2]

theorem recaman_nested_witness_area_balance
    (N : ℕ) (u : Fin (N+1) → ℤ) (a b : Fin N) (sa sb : Fin (N+1))
    (hwa : finite_walk_witness u sa a) (hwb : finite_walk_witness u sb b)
    (hab : a < b) (hstarts : sb < sa)
    (hgap : u b.castSucc = u a.castSucc + 1) :
    (∑ i ∈ Finset.Ico sb sa, (u i - u sb)) +
      (∑ i ∈ Finset.Ico a.castSucc b.castSucc, (u i - u sb)) =
      ((a.val - sa.val : ℕ) : ℤ) := by
  have h1 : sb ≤ sa := le_of_lt hstarts
  have h2 : sa ≤ a.castSucc := le_of_lt hwa.1
  have h3 : a.castSucc ≤ b.castSucc := le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hsplit :
    (∑ i ∈ Finset.Ico sb sa, (u i - u sb)) +
      (∑ i ∈ Finset.Ico sa a.castSucc, (u i - u sb)) +
      (∑ i ∈ Finset.Ico a.castSucc b.castSucc, (u i - u sb)) =
      ∑ i ∈ Finset.Ico sb b.castSucc, (u i - u sb) := by
    rw [recaman_nested_witness_area_balance_sum_Ico_split (fun i => u i - u sb) h1 h2]
    exact recaman_nested_witness_area_balance_sum_Ico_split (fun i => u i - u sb) (h1.trans h2) h3
  have h_usb : u sb = u sa + 1 := by
    have hwa_h := hwa.2.1
    have hwb_h := hwb.2.1
    omega
  have h_mid :
    ∑ i ∈ Finset.Ico sa a.castSucc, (u i - u sb) = -1 - ((a.val - sa.val : ℕ) : ℤ) := by
    have h_fn : (fun i => u i - u sb) = (fun i => (u i - u sa) - 1) := by
      ext i
      omega
    rw [h_fn, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Fin.card_Ico, Fin.val_castSucc, hwa.2.2]
  have h_tot : ∑ i ∈ Finset.Ico sb b.castSucc, (u i - u sb) = -1 := hwb.2.2
  omega
