import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDisjointGapLimit
import AFTD.Kb.Tcs.UlamBoundedOrderCost
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_flat_pair_test

Topic: combinatorics   Node: ac3a8feb45ee

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

For 3 ≤ t ≤ n, if J is an anticode of diameter at most n−t and F satisfies UShadow.Flat m F J, then F satisfies UShadow.Passes t m F, the proportional gap inequality on every set of at most m labels for every valid uniform constant on every two subfamilies with incompatible prescribed orders.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1400000
open Finset UBound UChoice UGapSpin UShadow

namespace UShadow
variable {n m t : ℕ}
def Passes (t m : ℕ) (F : Fam n) : Prop :=
  ∀ (C : Pool n), C.card ≤ m → ∀ (K : ℕ), Uniform C.card K →
    ∀ (p w : Word n), (¬ UPeel.meet p w C t) →
    ∀ A B : Fam n, A ⊆ F → B ⊆ F → (∀ a ∈ A, Same a p C) → (∀ b ∈ B, Same b w C) →
    min A.card B.card + K * (A.card + B.card) ≤ K * n.descFactorial (n-C.card)

lemma Flat.no_short {J F : Fam n} (h : Flat m F J) (hj : 2*J.card ≤ n.factorial)
    (C : Pool n) (cm : C.card ≤ m) (p : Word n) :
    ¬ cylinder p (univ \ C) ⊆ F := by
  let P := cylinder p (univ \ C)
  have sat : ClosedOn C P := by
    intro a ha b eq
    have same : Same a p C := by simpa using mem_cylinder.mp ha
    exact mem_cylinder.mpr (by simpa using eq.trans same)
  have ne : P.Nonempty := ⟨p,mem_cylinder.mpr (Same.refl _ _)⟩
  intro sub
  have l := h.half_of hj cm sat
  rw [inter_eq_right.mpr sub] at l
  change 2*P.card ≤ P.card at l
  have := card_pos.mpr ne
  omega
end UShadow

theorem ulam_flat_pair_test {n t m : ℕ} (ht : 3 ≤ t) (tn : t ≤ n)
    (F J : Fam n) (hj : Anti J (n-t)) (flat : Flat m F J) : Passes t m F := by
  intro C cm K gap p w _ A B af bf sa sb
  let L := n.descFactorial (n-C.card)
  have one (q : Word n) (Z : Fam n) (zf : Z ⊆ F) (co : ∀ a ∈ Z, Same a q C) :
      Z.card * n.factorial ≤ J.card * L := by
    let P := cylinder q (univ \ C)
    have sat : ClosedOn C P := by
      intro a ha b h
      have eq : Same a q C := by simpa using mem_cylinder.mp ha
      exact mem_cylinder.mpr (by simpa using h.trans eq)
    have cap := flat C cm P sat
    have sub : Z ⊆ F ∩ P := fun a ha => mem_inter.mpr
      ⟨zf ha,mem_cylinder.mpr (by simpa using co _ ha)⟩
    unfold P at cap
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at cap
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans cap
  have a := one p A af sa
  have b := one w B bf sb
  have c := (Nat.mul_le_mul_right n.factorial (min_le_left A.card B.card)).trans a
  have total := ulam_disjoint_gap_limit ht tn J hj gap
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  change _ ≤ K*L*n.factorial
  linarith only [c,Nat.mul_le_mul_left K (Nat.add_le_add a b), Nat.mul_le_mul_right L total]
