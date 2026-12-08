import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdLtTwice
import AFTD.Kb.NumberTheory.DavenportBoxRankOneMinimalZeroSumBound
import AFTD.Kb.NumberTheory.DavenportMultisetFourSupportToCounts
import AFTD.Kb.NumberTheory.PlanarIntegerCountsOfMinimalMultiset
import AFTD.Kb.NumberTheory.FinFourEquivSendingFirstPair
import AFTD.Kb.NumberTheory.IntegerSquareFourColumnAtomStrictBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# davenport_box_four_support_strict_bound

Topic: elementary_number_theory   Node: a0931b2b3bdd

Provenance: helper lemma.

Every minimal zero-sum multiset in the square with exactly four distinct vectors has length strictly below the conjectured extremal length.
-/

theorem davenport_box_four_support_strict_bound (m : ℕ) (hm : 2 ≤ m)
    (s : Multiset (ℤ × ℤ)) (hmin : multiset_is_minimal_zero_sum s)
    (hbox : ∀ v ∈ s, v ∈ int_box_two m) (hsupport : s.toFinset.card = 4) :
    s.card ≤ 4 * m ^ 2 - nat_least_prime_not_dvd m - 1 := by
  classical
  by_cases hline : ∀ u ∈ s, ∀ v ∈ s, u.1*v.2-u.2*v.1=0
  · have hs := davenport_box_rank_one_minimal_zero_sum_bound m hm s hmin hbox hline
    have hq := nat_least_prime_not_dvd_lt_twice m hm
    have hsq : 4*m ≤ 4*m^2 := by nlinarith
    omega
  push_neg at hline
  obtain ⟨p,hp,q,hq,hpq⟩ := hline
  obtain ⟨v,x,hv,hx,hvs,hrec,hcard⟩ := davenport_multiset_four_support_to_counts s hsupport
  have inrange (p : ℤ×ℤ) (hp : p∈s) : ∃ i, v i=p := by
    rw [hrec,Fin.sum_univ_four] at hp
    simp only [Multiset.mem_add,Multiset.mem_replicate] at hp
    rcases hp with ((⟨_,h⟩ | ⟨_,h⟩) | ⟨_,h⟩) | ⟨_,h⟩
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  obtain ⟨i,hi⟩ := inrange p hp
  obtain ⟨j,hj⟩ := inrange q hq
  have hij : i ≠ j := by rintro rfl; rw [←hi,←hj] at hpq; simp [mul_comm] at hpq
  obtain ⟨e,h0,h1⟩ := fin_four_equiv_sending_first_pair i j hij
  let w := fun k => v (e k)
  let c := fun k => x (e k)
  have hrec' : s = ∑ k, Multiset.replicate (c k) (w k) :=
    hrec.trans (Equiv.sum_comp e (fun k => Multiset.replicate (x k) (v k))).symm
  obtain ⟨ha,hb,hminimal⟩ := planar_integer_counts_of_minimal_multiset w c s hmin hrec'
  have result := integer_square_four_column_atom_strict_bound m hm
    (fun k => (w k).1) (fun k => (w k).2) (fun k => (c k : ℤ))
    (fun k => by exact_mod_cast hx (e k)) ha hb
    (by simpa [w,h0,h1,hi,hj,mul_comm] using hpq)
    (fun k => hbox _ (hvs (e k))) (hv.comp e.injective) hminimal
  have hc : s.card = ∑ k, c k := hcard.trans (Equiv.sum_comp e x).symm
  rw [← Nat.cast_sum,← hc] at result
  omega
