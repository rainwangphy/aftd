import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_nearly_complete_order

Topic: combinatorics   Node: 3a9ad9955e37

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

For natural t≥3 let Q be a pool of t+1 labels in Fin n and F a family satisfying UBound.Anti F (n−t). Let a be a word such that n.descFactorial (n−Q.card) is strictly less than (F ∩ UBound.cylinder a (Finset.univ ∖ Q)).card + (t−1)^(n−Q.card). Then UBound.dist a c Q ≤ 1 for every c in F.
-/

open Finset UBound

theorem ulam_nearly_complete_order {n t : ℕ} (ht : 3 ≤ t) (Q : Pool n)
    (size : Q.card = t+1) (F : Fam n) (ha : Anti F (n-t)) (a : Word n)
    (large : n.descFactorial (n-Q.card) <
      (F ∩ cylinder a (univ \ Q)).card + (t-1)^(n-Q.card)) :
    ∀ c ∈ F, UBound.dist a c Q ≤ 1 := by
  classical
  have qn : Q.card ≤ n := by simpa using card_le_univ Q
  let P := F ∩ cylinder a (univ \ Q)
  change n.descFactorial (n-Q.card) < P.card + (t-1)^(n-Q.card) at large
  have lower : (t-1)^(n-Q.card) ≤ n.descFactorial (n-Q.card) := by
    refine le_trans ?_ (Nat.pow_sub_le_descFactorial n (n-Q.card))
    exact Nat.pow_le_pow_left (by omega) _
  have ne : P.Nonempty := card_pos.mp (by omega)
  have pure : ∀ f ∈ P, Same f a Q := by
    intro f hf
    have co := mem_cylinder.mp (mem_inter.mp hf).2
    rwa [show univ \ (univ \ Q) = Q by ext; simp] at co
  intro c hc
  by_contra! far
  have clash := ulam_cross_extension_deficit Q ht (by omega) a c (by omega)
    P {c} ne (singleton_nonempty c) pure
    (by intro g hg; rw [mem_singleton] at hg; subst g; exact Same.refl _ _)
    (by
      intro f hf g hg
      rw [mem_singleton] at hg
      subst g
      have h := ha f (mem_inter.mp hf).1 c hc
      omega)
  rw [card_singleton] at clash
  omega
