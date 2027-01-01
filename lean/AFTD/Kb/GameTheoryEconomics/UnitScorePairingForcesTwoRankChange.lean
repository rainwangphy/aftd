import AFTD.Prelude

/-!
# unit_score_pairing_forces_two_rank_change

Topic: social_choice   Node: d0b172be052d

Provenance: helper lemma. OP-3476, Conjecture 1 of arXiv:2612.15764. Obstruction to a local algorithm proposed here for unit_score_pairing_lift.

For nine positions take scores one, one, four and six copies of five. Give each position i two ranks from zero through five, exhausting three copies of each rank. If their sums are the scores plus floor(i/3), but one less at the first position and one more at the last, such an assignment exists with both third ranks equal to two. Assignments for the unmodified sums also exist, and every such assignment has a zero in the third position.
-/

namespace NinePairTrap
def score (i : Fin 9) : ℕ := if i.val < 2 then 1 else if i.val = 2 then 4 else 5
def lo : Fin 9 → Fin 6 := ![0,0,2,1,1,2,3,3,3]
def hi : Fin 9 → Fin 6 := ![0,1,2,5,5,4,4,4,5]
def left : Fin 9 → Fin 6 := ![0,0,0,1,2,3,2,2,3]
def right : Fin 9 → Fin 6 := ![1,1,4,5,4,3,5,5,4]
end NinePairTrap

open Finset NinePairTrap in
theorem unit_score_pairing_forces_two_rank_change :
    ∃ d : Fin 9 → ℕ, d = (fun i => if i.val < 2 then 1 else if i.val = 2 then 4 else 5) ∧
      (∃ p q : Fin 9 → Fin 6, (∀ i, (p i).val + (q i).val + (if i.val=0 then 1 else 0) = d i + i.val/3 + (if i.val=8 then 1 else 0)) ∧
       (∀ j : Fin 6, (∑ i, ((if p i = j then 1 else 0) + (if q i = j then 1 else 0))) = 3) ∧
       p 2 = 2 ∧ q 2 = 2) ∧
      (∃ a b : Fin 9 → Fin 6, (∀ i, (a i).val + (b i).val = d i + i.val/3) ∧
       (∀ j : Fin 6, (∑ i, ((if a i = j then 1 else 0) + (if b i = j then 1 else 0))) = 3)) ∧
      ∀ a b : Fin 9 → Fin 6, (∀ i, (a i).val + (b i).val = d i + i.val/3) ∧
       (∀ j : Fin 6, (∑ i, ((if a i = j then 1 else 0) + (if b i = j then 1 else 0))) = 3) →
       a 2 = 0 ∨ b 2 = 0 := by
  refine ⟨NinePairTrap.score,rfl,⟨lo,hi,by decide,by decide,by decide⟩,
    ⟨NinePairTrap.left,NinePairTrap.right,by decide,by decide⟩,?_⟩
  rintro a b ⟨hs,hc⟩
  by_contra! bad
  have bound (i : Fin 9) :
      ((if a i = 0 then 1 else 0) + (if b i = 0 then 1 else 0)) ≤
        (if i.val < 2 then 1 else 0) := by
    have h := hs i
    unfold NinePairTrap.score at h
    by_cases hi : i = 2
    · subst i
      simp [bad.1,bad.2]
    have ne : i.val ≠ 2 := fun e => hi (Fin.ext e)
    split_ifs at h ⊢ <;> omega
  have h : (∑ i : Fin 9, if i.val < 2 then (1:ℕ) else 0) = 2 := by decide
  have w := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [hc,h] at w
  omega
