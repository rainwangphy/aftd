import AFTD.Prelude

/-!
# ulam_gap_mark_layer

Topic: combinatorics   Node: bcfa6b95594d

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

For two length-m lists of integers in [0,L], suppose all nonempty subsets on opposite sides with every cross sum greater than L have combined size at most m minus p. Add p extra copies of one arbitrary entry of each list to its sum. The two augmented sums together are at most (m+p)L.
-/

open Finset

theorem ulam_gap_mark_layer {m L : ℕ} (p : ℕ) (A B : ℕ → ℕ) (i j : ℕ)
    (hi : i < m) (hj : j < m) (ca : ∀ a < m, A a ≤ L) (cb : ∀ b < m, B b ≤ L)
    (cover : ∀ X Y : Finset ℕ, X ⊆ range m → Y ⊆ range m → X.Nonempty → Y.Nonempty →
      (∀ a ∈ X, ∀ b ∈ Y, L < A a + B b) → X.card + Y.card + p ≤ m) :
    ((∑ a ∈ range m, A a) + p * A i) + ((∑ b ∈ range m, B b) + p * B j) ≤ (m+p)*L := by
  let X (F : ℕ → ℕ) (t : ℕ) := (range m).filter fun a => t < F a
  let layer (F : ℕ → ℕ) (k t : ℕ) := (X F t).card + p * (if t < F k then 1 else 0)
  have count (c : ℕ) (hc : c ≤ L) : (∑ t ∈ range L, if t < c then 1 else 0) = c := by
    have e : ((range L).filter fun t => t < c) = range c := by
      ext t
      simp only [mem_filter, mem_range]
      omega
    rw [← card_filter, e, card_range]
  have mass (F : ℕ → ℕ) (k : ℕ) (hk : k < m) (cap : ∀ a < m, F a ≤ L) :
      (∑ t ∈ range L, layer F k t) = (∑ a ∈ range m, F a) + p * F k := by
    simp only [layer, X, card_filter, sum_add_distrib]
    rw [sum_comm, ← mul_sum, count _ (cap k hk)]
    exact congrArg (· + p * F k) (sum_congr rfl fun a ha => count _ (cap a (mem_range.mp ha)))
  have bound (F : ℕ → ℕ) (k t : ℕ) : layer F k t ≤ (X F t).card + p := by
    unfold layer
    split <;> simp
  have empty (F : ℕ → ℕ) (k t : ℕ) (hk : k < m) (h : ¬ (X F t).Nonempty) :
      layer F k t = 0 := by
    have ht : ¬ t < F k := fun q => h ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, q⟩⟩
    simp [layer, ht, not_nonempty_iff_eq_empty.mp h]
  have point (t : ℕ) (ht : t ∈ range L) : layer A i t + layer B j (L-1-t) ≤ m+p := by
    have ha := bound A i t
    have hb := bound B j (L-1-t)
    have sa : X A t ⊆ range m := filter_subset _ _
    have sb : X B (L-1-t) ⊆ range m := filter_subset _ _
    by_cases ea : (X A t).Nonempty
    · by_cases eb : (X B (L-1-t)).Nonempty
      · have h := cover _ _ sa sb ea eb (by
          intro a hax b hbx
          have := (mem_filter.mp hax).2
          have := (mem_filter.mp hbx).2
          omega)
        omega
      · rw [empty _ _ _ hj eb, add_zero]
        exact ha.trans (Nat.add_le_add_right ((card_le_card sa).trans (card_range m).le) p)
    · rw [empty _ _ _ hi ea, zero_add]
      exact hb.trans (Nat.add_le_add_right ((card_le_card sb).trans (card_range m).le) p)
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_range_reflect (layer B j), mass A i hi ca, mass B j hj cb,
    sum_const, card_range, smul_eq_mul, Nat.mul_comm L] at total
  exact total
