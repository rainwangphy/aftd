import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSumMergePair
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequenceMinimal
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequence
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdLtTwice
import AFTD.Kb.NumberTheory.MinimalZeroSumMergeNewSupport
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequenceProperties
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# davenport_box_four_support_near_extremal

Topic: elementary_number_theory   Node: b8ada567ce84

Provenance: helper lemma. Routine supporting construction for OP-197 following arXiv:2610.16562 Section2 and Corollary2. Minimality of the displayed S(m) is already checked inside the existing lower-bound proof. These helpers neither prove the upper bound nor claim a research advance.

For every natural m at least two there exists a minimal zero-sum multiset in the square [-m,m]^2 with exactly four distinct support points and length 4m squared minus q(m) minus one.
-/

theorem davenport_box_four_support_near_extremal (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Multiset (ℤ × ℤ),
      multiset_is_minimal_zero_sum s ∧
      (∀ v ∈ s, v ∈ int_box_two m) ∧
      s.toFinset.card = 4 ∧
      s.card = 4*m^2 - nat_least_prime_not_dvd m - 1 := by
  classical
  let q := nat_least_prime_not_dvd m
  let s := davenport_box_extremal_sequence m
  let A : ℤ × ℤ := (m,m)
  let B : ℤ × ℤ := (-(m:ℤ),(m:ℤ)-1)
  let C : ℤ × ℤ := ((m:ℤ)-q,-(m:ℤ))
  let i := q*(m-1)+m
  let j := 2*m^2-m*q
  let k := 2*m^2-m
  have hS : s=Multiset.replicate i A + Multiset.replicate j B + Multiset.replicate k C := rfl
  obtain ⟨hmin,hbox,hcard⟩ := davenport_box_extremal_sequence_properties m hm
  change multiset_is_minimal_zero_sum s at hmin
  change ∀ x ∈ s, x ∈ int_box_two m at hbox
  change s.card=4*m^2-q at hcard
  have hq : q < 2*m := nat_least_prime_not_dvd_lt_twice m hm
  have hi : 2 ≤ i := by dsimp [i]; omega
  have hj : 2 ≤ j := by
    have : m*(q+1) ≤ m*(2*m) := Nat.mul_le_mul_left m (by omega)
    dsimp [j]
    nlinarith [Nat.sub_add_cancel (show m*q ≤ 2*m^2 by nlinarith)]
  have hk : 2 ≤ k := by
    dsimp [k]
    have H : m+2 ≤ 2*m^2 := by nlinarith
    omega
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hAB : A ≠ B := by intro h; have := congrArg Prod.snd h; dsimp [A,B] at this; omega
  have hAC : A ≠ C := by intro h; have := congrArg Prod.snd h; dsimp [A,C] at this; omega
  have hBC : B ≠ C := by intro h; have := congrArg Prod.snd h; dsimp [B,C] at this; omega
  have hmem (z : ℤ×ℤ) : z ∈ s ↔ z=A ∨ z=B ∨ z=C := by
    rw [hS]
    simp only [Multiset.mem_add, Multiset.mem_replicate,hi0,hj0,hk0,not_false_eq_true,true_and]
    tauto
  have hfin : s.toFinset={A,B,C} := by ext z; simp [hmem]
  have hc3 : s.toFinset.card=3 := by rw [hfin]; simp [hAB,hAC,hBC]
  have hcntA : 2 ≤ s.count A := by
    rw [hS]; simpa [Multiset.count_replicate,hAB.symm,hAC.symm,hAB,hAC] using hi
  have hcntB : 2 ≤ s.count B := by
    rw [hS]; simpa [Multiset.count_replicate,hAB,hBC.symm,hAB.symm,hBC] using hj
  have hcntC : 2 ≤ s.count C := by
    rw [hS]; simpa [Multiset.count_replicate,hAC,hBC,hAC.symm,hBC.symm] using hk
  suffices pair : ∃ p, p≠C ∧ 2 ≤ s.count p ∧ p+C ∉ s ∧ p+C ∈ int_box_two m by
    obtain ⟨p,hp,hcp,hn,hin⟩ := pair
    obtain ⟨t,ht,hlen,hsupp⟩ := minimal_zero_sum_merge_new_support s p C hmin hp hcp hcntC hn
    refine ⟨t,ht,?_,?_,by omega⟩
    · intro v hv
      have hz : v∈t.toFinset := Multiset.mem_toFinset.mpr hv
      rw [hsupp,Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hin
      · exact hbox _ (Multiset.mem_toFinset.mp hz)
    · rw [hsupp,Finset.card_insert_of_notMem (by simpa using hn),hc3]
  by_cases hqm : q ≤ m
  · refine ⟨B,hBC,hcntB,?_,?_⟩
    · rw [hmem]
      rintro (h|h|h) <;> have e := congrArg Prod.snd h <;> dsimp [B,C,A] at e <;> omega
    · simp only [int_box_two,Finset.mem_product,Finset.mem_Icc,B,C,Prod.fst_add,Prod.snd_add]
      omega
  · refine ⟨A,hAC,hcntA,?_,?_⟩
    · rw [hmem]
      rintro (h|h|h) <;> have e := congrArg Prod.snd h <;> dsimp [B,C,A] at e <;> omega
    · simp only [int_box_two,Finset.mem_product,Finset.mem_Icc,A,C,Prod.fst_add,Prod.snd_add]
      omega
