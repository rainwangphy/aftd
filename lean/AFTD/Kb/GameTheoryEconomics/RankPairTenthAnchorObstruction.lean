import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_tenth_anchor_obstruction

Topic: social_choice   Node: 58d3b7d0da93

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Experiments 100869 and 100881. A failure of greedy deletion from a realizable binary X-ray. The ten prescribed pairs leave the singleton obstruction translated by five.

A strictly increasing list of 26 targets can be paired using every rank from 0 through 25 twice, taking rank floor(i/2) in every row i from 0 through 8. No pairing takes rank floor(i/2) in each of the first ten rows, even with the side freely chosen in each row.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Finset
namespace RankPeel

def original (i : Fin 26) : ℕ :=
  if i.val < 10 then i.val / 2 + 5 + i.val + (if i.val < 3 then 0 else 3)
  else if i.val < 19 then i.val+12 else i.val+18

private def left : Fin 26 → ℕ :=
  ![0,0,1,1,2,2,3,3,4,10,10,7,9,8,5,9,4,6,8,18,13,14,19,17,20,20]
private def right : Fin 26 → ℕ :=
  ![5,6,7,11,12,13,14,15,16,11,12,16,15,17,21,18,24,23,22,19,25,25,21,24,22,23]

private lemma represent :
    ∃ A B : Fin 26 → Fin 26, (∀ i, (A i).val + (B i).val = original i) ∧
      (∀ f : ℕ → ℕ, (∑ i, (f (A i).val + f (B i).val)) = 2 * ∑ r : Fin 26, f r.val) ∧
      (∀ i : Fin 26, i.val < 9 → (A i).val = i.val / 2) := by
  have al : ∀ i, left i < 26 := by decide +kernel
  have bl : ∀ i, right i < 26 := by decide +kernel
  refine ⟨fun i => ⟨left i,al i⟩,fun i => ⟨right i,bl i⟩,?_,?_,?_⟩
  · exact (show ∀ i, left i + right i = original i by decide +kernel)
  rotate_left
  · exact (show ∀ i : Fin 26, i.val < 9 → left i = i.val / 2 by decide +kernel)
  intro f
  let g (i : Fin 26) (r : Fin 26) :=
    (if left i = r.val then 1 else 0) + (if right i = r.val then 1 else 0)
  have col : ∀ r, (∑ i, g i r) = 2 := by unfold g; decide +kernel
  have one (m : ℕ) (h : m < 26) :
      (∑ r : Fin 26, (if m = r.val then 1 else 0) * f r.val) = f m := by
    rw [sum_eq_single_of_mem (⟨m,h⟩ : Fin 26) (mem_univ _) (fun r _ ne => ?_)]
    · simp
    have n : m ≠ r.val := fun e => ne (Fin.ext e.symm)
    simp [n]
  have row (i : Fin 26) : f (left i) + f (right i) = ∑ r : Fin 26, g i r * f r.val := by
    simp only [g,add_mul,sum_add_distrib,one _ (al i),one _ (bl i)]
  change (∑ i, (f (left i) + f (right i))) = _
  simp_rw [row]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun r _ => by rw [← sum_mul,col]

end RankPeel
open RankPeel
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem rank_pair_tenth_anchor_obstruction :
    StrictMono original ∧
    (∃ A B : Fin 26 → Fin 26, (∀ i, (A i).val + (B i).val = original i) ∧
      (∀ f : ℕ → ℕ, (∑ i, (f (A i).val + f (B i).val)) = 2 * ∑ r : Fin 26, f r.val) ∧
      (∀ i : Fin 26, i.val < 9 → (A i).val = i.val / 2)) ∧
    ¬ ∃ A B : Fin 26 → Fin 26, (∀ i, (A i).val + (B i).val = original i) ∧
      (∀ f : ℕ → ℕ, (∑ i, (f (A i).val + f (B i).val)) = 2 * ∑ r : Fin 26, f r.val) ∧
      (∀ i : Fin 26, i.val < 10 → (A i).val = i.val / 2 ∨ (B i).val = i.val / 2) := by
  refine ⟨?_,RankPeel.represent,?_⟩
  · exact (show ∀ i j, i < j → original i < original j by decide +kernel)
  rintro ⟨A,B,row,inv,pre⟩
  let f (r : ℕ) := if r < 11 then 2 else if r = 11 then 1 else 0
  let c (i : Fin 26) := if i.val < 3 then 4 else if i.val = 3 then 3 else if i.val < 19 then 2 else 0
  have h : (∑ i, (f (A i).val + f (B i).val)) ≤ ∑ i, c i := by
    apply sum_le_sum
    intro i _
    have w := row i
    unfold original at w
    have p := pre i
    by_cases small : i.val < 10
    · have hp := p small
      rw [if_pos small] at w
      unfold f c
      split_ifs at * <;> omega
    rw [if_neg small] at w
    unfold f c
    split_ifs at * <;> omega
  rw [inv,show (∑ r : Fin 26, f r.val) = 23 by unfold f; decide +kernel,
    show (∑ i, c i) = 45 by unfold c; decide +kernel] at h
  omega
