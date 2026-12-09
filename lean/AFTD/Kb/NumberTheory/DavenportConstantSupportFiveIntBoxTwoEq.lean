import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportConstantSupport
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportSquareFiveSupportExactUnpacked

/-!
# davenport_constant_support_five_int_box_two_eq

Topic: elementary_number_theory   Node: fd2a937d3da4

Provenance: helper lemma. arXiv:2610.16562 The Davenport constant of low-dimensional boxes

For every integer radius m ≥ 2, the Davenport constant of the square [-m, m]² restricted to sequences with support of size 5 equals 4m² - q(m) - 3 in ℕ∞, where q(m) is the least prime not dividing m.
-/

/-- The 5-support Davenport constant of [-m,m]² equals 4m²-q(m)-3. -/
theorem davenport_constant_support_five_int_box_two_eq (m : ℕ) (hm : 2 ≤ m) :
    davenport_constant_support 5 (↑(int_box_two m) : Set (ℤ × ℤ)) =
      ((4 * m ^ 2 - nat_least_prime_not_dvd m - 3 : ℕ) : ℕ∞) := by
  have hunpack := davenport_square_five_support_exact_unpacked m hm
  rcases hunpack with ⟨⟨s₀, hs₀_min, hs₀_box, hs₀_card5, hs₀_len⟩, hle⟩
  unfold davenport_constant_support
  apply le_antisymm
  · apply sSup_le
    intro b hb
    rcases hb with ⟨s, hs_box, hs_min, hs_card5, rfl⟩
    have hs_box' : ∀ v ∈ s, v ∈ int_box_two m := fun v hv => Finset.mem_coe.mp (hs_box v hv)
    have h_card_le := hle s hs_min hs_box' hs_card5
    exact WithTop.coe_le_coe.mpr h_card_le
  · apply le_sSup
    refine ⟨s₀, ?_, hs₀_min, hs₀_card5, ?_⟩
    · intro v hv
      exact Finset.mem_coe.mpr (hs₀_box v hv)
    · rw [hs₀_len]
