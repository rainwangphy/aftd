import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.FourPointKernelAtomStrictIfBoundaryGap
import AFTD.Kb.NumberTheory.DavenportFourBoundaryCircuitUpperBound
import AFTD.Kb.NumberTheory.DavenportFourBoundaryCircuitsStrictGap

/-!
# integer_square_four_column_atom_strict_bound

Topic: elementary_number_theory   Node: c13e85b9a8a2

Provenance: original. Related work: arXiv:2610.16562, Theorem 1 and Conjecture 1

Fix a natural radius m ≥ 2 and integer coordinate arrays a,b and an integer multiplicity array x, each indexed by Fin 4. Assume every x(i)>0, both weighted coordinate sums ∑ x(i)a(i) and ∑ x(i)b(i) vanish, and a(0)b(1)−a(1)b(0) is nonzero. The four pairs (a(i),b(i)) are distinct and each belongs to int_box_two m. Assume that any integer array y on the same four indices with 0≤y(i)≤x(i) and with both weighted coordinate sums zero is either the zero array or x. Then ∑ x(i) is strictly less than the integer cast of the natural number 4m²−nat_least_prime_not_dvd m, where nat_least_prime_not_dvd m is the least prime not dividing m.
-/

open Finset

theorem integer_square_four_column_atom_strict_bound
    (m : ℕ) (hm : 2 ≤ m) (a b x : Fin 4 → ℤ) (hx : ∀ i, 0 < x i)
    (hxa : (∑ i, x i*a i)=0) (hxb : (∑ i, x i*b i)=0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hbox : ∀ i, (a i,b i) ∈ int_box_two m)
    (hinj : Function.Injective (fun i : Fin 4 => (a i,b i)))
    (hmin : ∀ y : Fin 4 → ℤ, (∀ i, 0≤y i) → (∀ i, y i≤x i) →
      (∑ i,y i*a i)=0 → (∑ i,y i*b i)=0 → y=0 ∨ y=x) :
    (∑ i,x i) < ((4*m^2-nat_least_prime_not_dvd m : ℕ):ℤ) := by
  apply four_point_kernel_atom_strict_if_boundary_gap a b x hx hxa hxb hind hmin
    ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) (by positivity)
  · intro z hz
    obtain ⟨hz0,hzn,hboundary,hza,hzb,hprim⟩ := hz
    exact davenport_four_boundary_circuit_upper_bound m hm a b x z hx hxa hxb hind hbox hinj
      hz0 hzn hboundary hza hzb hprim
  · exact davenport_four_boundary_circuits_strict_gap m hm a b x hx hxa hxb hind hbox hinj
