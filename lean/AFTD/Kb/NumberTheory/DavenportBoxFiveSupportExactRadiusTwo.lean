import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportSquareFiveSupportExactUnpacked

/-!
# davenport_box_five_support_exact_radius_two

Topic: elementary_number_theory   Node: 65d78812a373

Provenance: helper lemma. arXiv:2610.16562 The Davenport constant of low-dimensional boxes

For radius m = 2, the maximum length of a minimal zero-sum multiset in [-2, 2]² with exactly five distinct support points is 10.
-/

/-- The maximum length of a 5-support minimal zero-sum multiset in [-2,2]² is 10. -/
theorem davenport_box_five_support_exact_radius_two :
    IsGreatest {n : ℕ | ∃ s : Multiset (ℤ × ℤ), multiset_is_minimal_zero_sum s ∧
      (∀ v ∈ s, v ∈ int_box_two 2) ∧ s.toFinset.card = 5 ∧ s.card = n} 10 := by
  have h := davenport_square_five_support_exact_unpacked 2 (by decide)
  rw [nat_least_prime_not_dvd_two] at h
  norm_num at h
  rcases h with ⟨⟨s, hmin, hbox, hsupp, hcard⟩, hle⟩
  refine ⟨⟨s, hmin, fun ⟨a, b⟩ hab => hbox a b hab, hsupp, hcard⟩, ?_⟩
  rintro n ⟨s', hmin', hbox', hsupp', rfl⟩
  exact hle s' hmin' (fun a b hab => hbox' (a, b) hab) hsupp'
