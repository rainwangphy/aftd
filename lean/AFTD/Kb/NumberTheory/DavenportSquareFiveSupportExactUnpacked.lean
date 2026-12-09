import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportBoxFiveSupportExact
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# davenport_square_five_support_exact_unpacked

Topic: elementary_number_theory   Node: f47b536dd354

Provenance: formalization of a published result. Source: arXiv:2610.16562 The Davenport constant of low-dimensional boxes

For every integer radius m ≥ 2, the maximum length, counting multiplicity, of a minimal zero-sum multiset of integer vectors in [-m, m]² with exactly five distinct support points is 4m² - q(m) - 3, where q(m) is the least prime not dividing m: there exists such a multiset of length 4m² - q(m) - 3, and every such multiset has length at most 4m² - q(m) - 3.
-/

/-- The maximum length of a 5-support minimal zero-sum multiset in [-m,m]² is 4m²-q(m)-3. -/
theorem davenport_square_five_support_exact_unpacked (m : ℕ) (hm : 2 ≤ m) :
    (∃ s : Multiset (ℤ × ℤ), multiset_is_minimal_zero_sum s ∧
      (∀ v ∈ s, v ∈ int_box_two m) ∧ s.toFinset.card = 5 ∧ s.card = 4 * m ^ 2 - nat_least_prime_not_dvd m - 3) ∧
    ∀ s : Multiset (ℤ × ℤ), multiset_is_minimal_zero_sum s →
      (∀ v ∈ s, v ∈ int_box_two m) → s.toFinset.card = 5 → s.card ≤ 4 * m ^ 2 - nat_least_prime_not_dvd m - 3 := by
  have h := davenport_box_five_support_exact m hm
  rcases h with ⟨h1, h2⟩
  exact ⟨h1, fun s hs hsb hsc => h2 ⟨s, hs, hsb, hsc, rfl⟩⟩
