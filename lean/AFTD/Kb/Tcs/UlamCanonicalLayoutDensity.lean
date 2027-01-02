import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamTraceIsoperimetry
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_canonical_layout_density

Topic: combinatorics   Node: 080e9566d58e

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For a set A of increasing-mark layout representatives at S, UVote.density (UGapMass.up S A) is A.card divided by (UGapSpin.reps S).card. The lifted family allows any order on the marked slots of a layout in A.
-/

open Finset UBound UGapSpin

namespace UGapMass
variable {n : ℕ}

noncomputable def canon (S : Pool n) (w : Word n) : Word n :=
  (rep_full S w).choose

lemma mem (S : Pool n) (w : Word n) : canon S w ∈ reps S :=
  (rep_full S w).choose_spec.1

lemma agree (S : Pool n) (w : Word n) : Agree S (canon S w) w :=
  (rep_full S w).choose_spec.2.symm

lemma fix {S : Pool n} {p : Word n} (hp : p ∈ reps S) : canon S p = p :=
  (agree S p).fill ((rep_iff.mp (UGapMass.mem S p)).trans (rep_iff.mp hp).symm)

lemma same {S : Pool n} {p q : Word n} (h : Agree S p q) : canon S p = canon S q :=
  ((agree S p).trans (h.trans (agree S q).symm)).fill
    ((rep_iff.mp (UGapMass.mem S p)).trans (rep_iff.mp (UGapMass.mem S q)).symm)

noncomputable def up (S : Pool n) (A : Fam n) : Fam n := by
  classical
  exact univ.filter fun w => canon S w ∈ A

lemma mem_up {S : Pool n} {A : Fam n} {w : Word n} : w ∈ up S A ↔ canon S w ∈ A := by
  classical
  simp only [up,mem_filter,mem_univ,true_and]

-- On a representative outside A, no word in the lifted family can occur.
private lemma upper (S : Pool n) (A : Fam n) (hs : A ⊆ reps S) :
    (up S A).card ≤ A.card * S.card.factorial := by
  classical
  have bound (p : Word n) (hp : p ∈ reps S) :
      (line S (up S A) p).card ≤ if p ∈ A then S.card.factorial else 0 := by
    by_cases h : p ∈ A
    · rw [if_pos h]
      exact UGapNeighbors.cap S (up S A) p
    have empty : line S (up S A) p = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
      obtain ⟨hw',agree'⟩ := mem_line.mp hw
      have hit := mem_up.mp hw'
      rw [← same agree',UGapMass.fix hp] at hit
      exact h hit
    simp only [if_neg h,empty,card_empty,le_refl]
  rw [← UGapSpin.total S (up S A)]
  refine (sum_le_sum bound).trans_eq ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,smul_eq_mul]

lemma full (S : Pool n) : (reps S).card * S.card.factorial = n.factorial := by
  have sn : S.card ≤ n := by simpa using card_le_univ S
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n S.card)
  rw [show n - (n - S.card) = S.card by omega] at h
  rw [size_reps,mul_comm]
  exact h

-- The two upper bounds exhaust the ambient space, so each is sharp.
lemma card_up (S : Pool n) (A : Fam n) (hs : A ⊆ reps S) :
    (up S A).card = A.card * S.card.factorial := by
  classical
  have complement : up S (reps S \ A) = univ \ up S A := by
    ext w
    simp only [mem_up,mem_sdiff,UGapMass.mem,mem_univ,true_and]
  have count : (up S (reps S \ A)).card + (up S A).card = n.factorial := by
    rw [complement,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    simp only [Word,Fintype.card_perm,Fintype.card_fin]
  have total : (reps S \ A).card * S.card.factorial + A.card * S.card.factorial =
      n.factorial := by
    rw [← add_mul,card_sdiff_add_card_eq_card hs,full]
  have left := upper S A hs
  have right := upper S (reps S \ A) sdiff_subset
  omega

end UGapMass

theorem ulam_canonical_layout_density {n : ℕ} (S : Pool n) (A : Fam n) (hs : A ⊆ reps S) :
    UVote.density (UGapMass.up S A) = (A.card : ℝ) / (reps S).card := by
  have rp : 0 < (reps S).card := by
    rw [size_reps]
    exact Nat.descFactorial_pos.mpr (Nat.sub_le n S.card)
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have r : ((reps S).card : ℝ) ≠ 0 := by exact_mod_cast rp.ne'
  rw [UVote.density,UGapMass.card_up S A hs,div_eq_div_iff h r,← UGapMass.full S,
    Nat.cast_mul,Nat.cast_mul]
  ring
