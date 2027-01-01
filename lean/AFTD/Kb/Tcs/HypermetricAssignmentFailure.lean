import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypermetric_assignment_failure

Topic: combinatorics   Node: 7a20f7f26cf0

Provenance: original. Related work: OP-4383, counterexample to the single matching arithmetic mean approach to arXiv:2612.38194, Conjecture 1.6. The arrays arise from four equatorial cardinal directions, the north pole, and the interior sites (±7/10,±7/10,0) in cyclic order.

On indices i,k in Fin 5 let A be zero on the diagonal, two for opposite indices among the first four cyclic indices, and one otherwise. For i<4 and j in Fin 4 set Xᵢⱼ=3/10 if i equals j or j+1 modulo four, and 17/10 otherwise. Set X₄ⱼ=1. On Fin 4 set Bⱼⱼ=1/100, Bⱼₗ=99/50 on opposite indices and one otherwise. For every permutation p of Fin 5 the sum over l<j<4 of A(p(j),p(l))Bⱼₗ/(X(p(j),l)X(p(l),j)) plus the sum over j<4 of A(p(j),p(4))Bⱼⱼ/(X(p(j),j)X(p(4),j)) is strictly greater than 10. All array entries and sums are rational.
-/

theorem hypermetric_assignment_failure :
    let A : Fin 5 → Fin 5 → ℚ := fun i k =>
      if i = k then 0 else if i.val < 4 ∧ k.val < 4 ∧ (i.val+2)%4 = k.val then 2 else 1
    let X : Fin 5 → Fin 4 → ℚ := fun i j =>
      if i.val = 4 then 1 else if i.val = j.val ∨ i.val = (j.val+1)%4 then 3/10 else 17/10
    let B : Fin 4 → Fin 4 → ℚ := fun j l =>
      if j = l then 1/100 else if (j.val+2)%4 = l.val then 99/50 else 1
    ∀ p : Equiv.Perm (Fin 5),
      10 < (∑ j : Fin 4, ∑ l ∈ Finset.Iio j,
        A (p j.castSucc) (p l.castSucc) * B j l /
          (X (p j.castSucc) l * X (p l.castSucc) j)) +
        ∑ j : Fin 4, A (p j.castSucc) (p 4) * B j j /
          (X (p j.castSucc) j * X (p 4) j) := by
  intro A X B p
  let f (a b : Fin 5) (j l : Fin 4) := A a b * B j l / (X a l * X b j)
  have test :
      ∀ a b c d e : Fin 5, (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
        a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e) →
        10 < f b a 1 0 + (f c a 2 0 + f c b 2 1) +
          (f d a 3 0 + f d b 3 1 + f d c 3 2) +
          (f a e 0 0 + f b e 1 1 + f c e 2 2 + f d e 3 3) := by
    unfold f A B X
    decide +kernel
  have h := test (p 0) (p 1) (p 2) (p 3) (p 4) (by simp)
  have i0 : Finset.Iio (0 : Fin 4) = ∅ := by decide
  have i1 : Finset.Iio (1 : Fin 4) = {0} := by decide
  have i2 : Finset.Iio (2 : Fin 4) = {0,1} := by decide
  have i3 : Finset.Iio (3 : Fin 4) = {0,1,2} := by decide
  simp only [Fin.sum_univ_four,i0,i1,i2,i3,Finset.sum_empty,Finset.sum_singleton,
    Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Fin.isValue,
    Fin.reduceEq,not_false_eq_true,false_or,zero_add, add_assoc]
  simp only [add_assoc] at h
  exact h
