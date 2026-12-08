import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.FourPointPrimitiveBoundaryKernelIsAtom
import AFTD.Kb.NumberTheory.DavenportExtremalSupportSymmetryOverlap
import AFTD.Kb.NumberTheory.DavenportBoundaryGapOfClassification
import AFTD.Kb.NumberTheory.DavenportFourBoundaryCircuitUpperBound
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.FourPointEqualLongBoundaryCircuitsImpossible
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# davenport_four_boundary_circuits_strict_gap

Topic: elementary_number_theory   Node: 44e0ef0c1785

Provenance: helper lemma.

For four distinct box vectors with a strictly positive rank-two kernel relation, two distinct primitive boundary circuits cannot both have the extremal three-support length.
-/

theorem davenport_four_boundary_circuits_strict_gap
    (m : ℕ) (hm : 2 ≤ m) (a b x : Fin 4 → ℤ) (hx : ∀ i, 0 < x i)
    (hxa : (∑ i, x i*a i) = 0) (hxb : (∑ i, x i*b i) = 0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hbox : ∀ i, (a i, b i) ∈ int_box_two m)
    (hinj : Function.Injective (fun i : Fin 4 => (a i, b i))) :
    let Boundary := fun z : Fin 4 → ℤ =>
      (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ (∃ i, z i = 0) ∧
      (∑ i, z i*a i) = 0 ∧ (∑ i, z i*b i) = 0 ∧
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ z i) → d ∣ 1)
    let B : ℤ := (4 * m ^ 2 - nat_least_prime_not_dvd m : ℕ)
    ∀ u v, Boundary u → Boundary v → u ≠ v →
      (∑ i, u i) < B ∨ (∑ i, v i) < B := by
  have hupper : ∀ z : Fin 4 → ℤ, (∀ i, 0≤z i) → z≠0 → (∃ i,z i=0) →
      (∑ i,z i*a i)=0 → (∑ i,z i*b i)=0 →
      (∀ d : ℕ, (∀ i,(d:ℤ)∣z i) → d∣1) →
      (∑ i,z i) ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
    intro z hz0 hzn hboundary hza hzb hprim
    exact davenport_four_boundary_circuit_upper_bound m hm a b x z hx hxa hxb hind hbox hinj
      hz0 hzn hboundary hza hzb hprim
  dsimp only
  intro u v hu hv hne
  obtain ⟨hu0,hun,huz,hua,hub,hup⟩ := hu
  obtain ⟨hv0,hvn,hvz,hva,hvb,hvp⟩ := hv
  have huB := hupper u hu0 hun huz hua hub hup
  have hvB := hupper v hv0 hvn hvz hva hvb hvp
  by_cases h : (∑ i,u i) < ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ)
  · exact Or.inl h
  · by_cases h' : (∑ i,v i) < ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ)
    · exact Or.inr h'
    · exfalso
      have heq : (∑ i,u i)=(∑ i,v i) := by omega
      obtain ⟨hq,hnot,hq2,_⟩ := nat_least_prime_not_dvd_spec_and_bounds m hm
      have hqstrict : nat_least_prime_not_dvd m < 2*m := by
        by_contra! hh
        have he : nat_least_prime_not_dvd m=2*m := by omega
        have hd : nat_least_prime_not_dvd m ∣ 2*m := by rw [←he]
        rcases (Nat.Prime.dvd_mul hq).mp hd with htwo | hm'
        · have hh := Nat.le_of_dvd (by omega : 0<2) htwo
          omega
        · exact hnot hm'
      have hsub : 2*m ≤ 4*m^2 := by nlinarith
      have hsub' : nat_least_prime_not_dvd m ≤ 4*m^2 := by omega
      have ha := Nat.sub_add_cancel hsub
      have hb := Nat.sub_add_cancel hsub'
      have hnat : 4*m^2-2*m < 4*m^2-nat_least_prime_not_dvd m := by omega
      have hz : ((4*m^2-2*m:ℕ):ℤ) < ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by exact_mod_cast hnat
      have hlarge : ((4*m^2-2*m:ℕ):ℤ) < ∑ i,u i := by omega
      exact four_point_equal_long_boundary_circuits_impossible m hm a b x u v hx hxa hxb hind hbox hinj
        hu0 hua hub huz hup hv0 hva hvb hvz hvp hne heq hlarge
