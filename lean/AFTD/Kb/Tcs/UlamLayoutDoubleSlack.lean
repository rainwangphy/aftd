import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutUniformExpansion
import AFTD.Kb.Tcs.UlamDoubleLayoutRigidity
import AFTD.Kb.Tcs.UlamLayoutOrderApproximation
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_layout_double_slack

Topic: combinatorics   Node: 8362ecc572ad

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For every natural t≥39 there exists a positive natural L such that for any n, any t-set S and any t-sharing family F, L times the total number of fillings capped at two per layout, plus the number of empty layouts, is at most L times n.descFactorial (n−t). Use UGapSpin.reps S to count layouts and UGapNeighbors.holes S F for empty layouts.
-/

set_option maxHeartbeats 900000
namespace UGapSlack
open UBound Finset UGapSpin UGapNeighbors UGapOrbit
open scoped Classical
variable {n t : ℕ} {S : Pool n} {F : Fam n}

noncomputable def mass (S : Pool n) (F : Fam n) :=
  ∑ p ∈ reps S, min 2 (UGapSpin.line S F p).card

noncomputable def doubles (S : Pool n) (F : Fam n) :=
  (reps S).filter (Double S F)

lemma total (S : Pool n) (F : Fam n) :
    mass S F + (UGapNeighbors.holes S F).card = (reps S).card + (doubles S F).card := by
  have count (P : Word n → Prop) : ((reps S).filter P).card =
      ∑ p ∈ reps S, if P p then (1:ℕ) else 0 := by simp
  have units : (reps S).card = ∑ _p ∈ reps S, (1:ℕ) := by simp
  unfold mass UGapNeighbors.holes doubles
  rw [count (Hole S F),count (Double S F),units,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : Hole S F p <;> by_cases h2 : Double S F p <;>
    simp only [h1,h2,if_true,if_false] <;>
    simp only [Hole,Double,← card_eq_zero] at h1 h2 <;> omega

lemma excess (S : Pool n) (F : Fam n) :
    F.card ≤ (reps S).card + S.card.factorial*(doubles S F).card := by
  have count (P : Word n → Prop) : ((reps S).filter P).card =
      ∑ p ∈ reps S, if P p then (1:ℕ) else 0 := by simp
  have units : (reps S).card = ∑ _p ∈ reps S, (1:ℕ) := by simp
  unfold doubles
  rw [← UGapSpin.total S F,count (Double S F),units,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have cap := UGapNeighbors.cap S F p
  unfold Double
  split_ifs <;> simp only [mul_one,mul_zero] <;> omega

lemma link (st : S.card = t) (ha : Anti F (n-t)) :
    UGapOrbit.Forces S (doubles S F) (UGapNeighbors.holes S F) := by
  refine ⟨filter_subset _ _,fun _ hx => (UGapNeighbors.missing.mp hx).1,?_⟩
  intro p hp q hq edge
  refine UGapNeighbors.missing.mpr ⟨hq,UGapSpin.exclude (mem_filter.mp hp).2 ?_⟩
  intro a ah b bh
  obtain ⟨af,ap⟩ := mem_line.mp ah
  obtain ⟨bf,bq⟩ := mem_line.mp bh
  have big := ha a af b bf
  have sn : S.card ≤ n := by simpa using card_le_univ S
  exact edge a b ap bq (by omega)

end UGapSlack
open UBound Finset UGapSlack UGapNeighbors UGapSpin
open scoped Classical

theorem ulam_layout_double_slack (t : ℕ) (ht : 39 ≤ t) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, ∀ S : Pool n, S.card = t → ∀ F : Fam n,
      Anti F (n-t) →
      L * (∑ p ∈ reps S, min 2 (UGapSpin.line S F p).card) + (UGapNeighbors.holes S F).card ≤
      L * n.descFactorial (n-t) := by
  obtain ⟨K,kp,expand⟩ := ulam_layout_uniform_expansion t ht
  refine ⟨K+1,by omega,?_⟩
  intro n S st F ha
  have f := UGapSlack.link st ha
  have pair : UGapSlack.mass S F ≤ n.descFactorial (n-t) := by
    subst t
    exact (ulam_double_layout_rigidity S (by omega) F ha).1
  have tot := UGapSlack.total S F
  have sub : UGapSlack.doubles S F ⊆ reps S \ UGapNeighbors.holes S F := by
    intro p hp
    refine mem_sdiff.mpr ⟨f.1 hp,fun h => ?_⟩
    have d := (mem_filter.mp hp).2
    unfold Double at d
    rw [show UGapSpin.line S F p = ∅ from (UGapNeighbors.missing.mp h).2,card_empty] at d
    omega
  have cnt := card_le_card sub
  rw [card_sdiff_of_subset f.2.1,size_reps,st] at cnt
  rw [size_reps,st] at tot
  have bound := card_le_card f.2.1
  rw [size_reps,st] at bound
  have pay := expand n S st _ _ f (by omega)
  have balance := congrArg (fun k => K*k) tot
  simp only [mul_add] at balance
  change (K+1) * UGapSlack.mass S F + _ ≤ _
  simp only [add_mul,one_mul] at pay ⊢
  omega
