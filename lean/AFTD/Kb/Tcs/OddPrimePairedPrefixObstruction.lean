import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchors

/-!
# odd_prime_paired_prefix_obstruction

Topic: graphs   Node: 69d990ca1b78

Provenance: helper lemma. Obstruction to the proposed paired prefix in the transfer strategy for OP-4714, detected at order 6793 in experiment 98703. It concerns this restricted assignment alone.

For every integer n from 5614 through 7051, assigning 101 and 103 to 41 and 107 and 109 to 43 prevents any permutation from satisfying the prime requirements on all odd labels. There are no assumptions on other assigned values.
-/

theorem odd_prime_paired_prefix_obstruction {n : ℕ} (lo : 5614 ≤ n) (hi : n < 7052)
    (a : ℕ → ℕ) (h₁ : a 101 = 41) (h₂ : a 103 = 41)
    (h₃ : a 107 = 43) (h₄ : a 109 = 43) :
    ¬ ∃ e : Equiv.Perm (Fin n), ∀ i, odd_label_anchors a i ⊆ ((e i).val + 1).primeFactors := by
  rintro ⟨e, he⟩
  have both (i : Fin n) (r s : ℕ) (hr : r.Prime) (hs : s.Prime)
      (har : a r = 41) (has : a s = 43) (hri : 3*r < 2*n) (hsi : 3*s < 2*n)
      (hx : 2 * i.val + 1 = r*s) :
      (e i).val ∈ ({1762, 3525, 5288} : Finset ℕ) := by
    have key (q : ℕ) (hq : q.Prime) (hb : 3*q < 2*n) (hd : q ∣ r*s) :
        a q ∣ (e i).val + 1 := by
      apply Nat.dvd_of_mem_primeFactors
      apply he
      apply Finset.mem_image.mpr
      refine ⟨q, Finset.mem_filter.mpr ⟨?_, hb⟩, rfl⟩
      exact Nat.mem_primeFactors.mpr ⟨hq, hx.symm ▸ hd, by omega⟩
    have ha := key r hr hri (dvd_mul_right r s)
    have hb := key s hs hsi (dvd_mul_left s r)
    rw [har] at ha
    rw [has] at hb
    have hmul := (show Nat.Coprime 41 43 by decide).mul_dvd_of_dvd_of_dvd ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  let S : Finset (Fin n) := {⟨5403, by omega⟩, ⟨5504, by omega⟩,
    ⟨5510, by omega⟩, ⟨5613, by omega⟩}
  let f : Fin n → ℕ := fun i => (e i).val
  have hmap : Set.MapsTo f S (↑({1762, 3525, 5288} : Finset ℕ) : Set ℕ) := by
    intro i hi
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact both _ 101 107 (by decide) (by decide) h₁ h₃ (by omega) (by omega) rfl
    · exact both _ 101 109 (by decide) (by decide) h₁ h₄ (by omega) (by omega) rfl
    · exact both _ 103 107 (by decide) (by decide) h₂ h₃ (by omega) (by omega) rfl
    · exact both _ 103 109 (by decide) (by decide) h₂ h₄ (by omega) (by omega) rfl
  have hf : Function.Injective f := Fin.val_injective.comp e.injective
  have h := Finset.card_le_card_of_injOn f hmap hf.injOn
  have hS : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, Fin.ext_iff]
  rw [hS] at h
  exact (by decide : ¬ 4 ≤ ({1762, 3525, 5288} : Finset ℕ).card) h
