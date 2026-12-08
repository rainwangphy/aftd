import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.FourPointPrimitiveBoundaryKernelIsAtom
import AFTD.Kb.NumberTheory.FourPointBoundaryUpperOfTriangleBound
import AFTD.Kb.NumberTheory.DavenportBoxPrimitiveTriangleBound
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# davenport_four_boundary_circuit_upper_bound

Topic: elementary_number_theory   Node: 86fd4c57b7d7

Provenance: helper lemma.

Every primitive nonnegative boundary circuit of a positive rank-two four-column box kernel has length at most the published three-support extremal bound.
-/

theorem davenport_four_boundary_circuit_upper_bound
    (m : ℕ) (hm : 2 ≤ m) (a b x z : Fin 4 → ℤ) (hx : ∀ i, 0 < x i)
    (hxa : (∑ i, x i*a i) = 0) (hxb : (∑ i, x i*b i) = 0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hbox : ∀ i, (a i, b i) ∈ int_box_two m)
    (hinj : Function.Injective (fun i : Fin 4 => (a i, b i)))
    (hz : ∀ i, 0 ≤ z i) (hzn : z ≠ 0) (hboundary : ∃ i, z i = 0)
    (hza : (∑ i, z i*a i) = 0) (hzb : (∑ i, z i*b i) = 0)
    (hprim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ z i) → d ∣ 1) :
    (∑ i, z i) ≤ ((4 * m ^ 2 - nat_least_prime_not_dvd m : ℕ) : ℤ) := by
  apply four_point_boundary_upper_of_triangle_bound m hm a b x z hx hxa hxb hind hbox hinj
    hz hza hzb hboundary hprim
  intro p q r hp hq hr hsign
  exact davenport_box_primitive_triangle_bound m hm p q r hp hq hr hsign
