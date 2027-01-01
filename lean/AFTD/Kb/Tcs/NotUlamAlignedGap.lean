import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# not_ulam_aligned_gap

Topic: combinatorics   Node: e0675ca0246a

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Local obstruction to choosing insertion gaps for a symmetric pair. Experiment 97637. UAligned.agree means that the two rank functions agree in order on a triple in the given alphabet.

Two orders with x before y can share a triple both as given and after swapping x,y in the second order, yet lose all common triples on deleting x, and also on deleting y.
-/

namespace UAligned
open UBound Finset
abbrev Ranks := Fin 5 → Fin 5
def agree (p q : Ranks) (S : Pool 5) : Bool :=
  decide (∃ T ∈ S.powersetCard 3, ∀ x ∈ T, ∀ y ∈ T, p x < p y ↔ q x < q y)

def p : Ranks := ![1,2,4,0,3]
def q : Ranks := ![3,0,2,1,4]
lemma isp : Function.Bijective p := by
  apply Finite.injective_iff_bijective.mp
  exact fun i j => (show ∀ a b, p a = p b → a = b by decide +kernel) i j
lemma isq : Function.Bijective q := by
  apply Finite.injective_iff_bijective.mp
  exact fun i j => (show ∀ a b, q a = q b → a = b by decide +kernel) i j

end UAligned

open UAligned UBound Finset

theorem not_ulam_aligned_gap :
    ¬ (∀ a b : Word 5, ∀ x y : Fin 5, pos a x < pos a y → pos b x < pos b y →
      agree a.symm b.symm univ = true →
      agree a.symm (b.trans (Equiv.swap x y)).symm univ = true →
      agree a.symm b.symm (univ \ {x}) = true ∨
      agree a.symm b.symm (univ \ {y}) = true) := by
  intro h
  have g := h (Equiv.ofBijective p isp).symm (Equiv.ofBijective q isq).symm 3 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (show ¬ (agree p q (univ \ {3}) = true ∨ agree p q (univ \ {4}) = true)
    by decide +kernel) g
