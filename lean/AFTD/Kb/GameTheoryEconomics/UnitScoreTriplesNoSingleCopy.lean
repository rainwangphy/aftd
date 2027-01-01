import AFTD.Prelude

/-!
# unit_score_triples_no_single_copy

Topic: social_choice   Node: 5a3ba251d30d

Provenance: helper lemma. OP-3476, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. Barrier to compressing repeated target sums in unit_score_pairing_lift.

The sequence consisting of three copies each of 2, 5, 6 and 9 is nondecreasing with positive proper prefix slack, zero total slack, and no jump of two across a triple boundary. It admits pairs of ranks from zero to seven with sums equal to the scores plus floor of the zero-based index over three, using three copies of each rank. Nevertheless one cannot pair a single copy of the ranks zero through seven to give the four sums 2, 6, 8 and 12 once each.
-/

namespace TripleCopyBarrier
def score : Fin 12 → ℕ := ![2,2,2,5,5,5,6,6,6,9,9,9]
def left : Fin 12 → Fin 8 := ![0,0,1,0,2,3,1,3,4,5,5,6]
def right : Fin 12 → Fin 8 := ![2,2,1,6,4,3,7,5,4,7,7,6]
end TripleCopyBarrier

open Finset TripleCopyBarrier in
theorem unit_score_triples_no_single_copy :
    ∃ d : Fin 12 → ℕ, d = ![2,2,2,5,5,5,6,6,6,9,9,9] ∧
    (∀ i j : Fin 12, i ≤ j → d i ≤ d j) ∧
    (∀ i j : Fin 12, i.val + 1 = j.val → j.val % 3 = 0 → d j ≠ d i + 2) ∧
    (∀ k : Fin 12, 0 < k.val →
      0 < ∑ i : Fin 12, if i.val < k.val then (d i : ℤ) - i.val else 0) ∧
    (∑ i : Fin 12, ((d i : ℤ) - i.val)) = 0 ∧
    (∃ a b : Fin 12 → Fin 8, (∀ i, (a i).val + (b i).val = d i + i.val/3) ∧
      (∀ j : Fin 8, (∑ i, ((if a i = j then 1 else 0) + (if b i = j then 1 else 0))) = 3)) ∧
    ¬ ∃ p : Equiv.Perm (Fin 8),
      (p 0).val + (p 1).val = 2 ∧ (p 2).val + (p 3).val = 6 ∧
      (p 4).val + (p 5).val = 8 ∧ (p 6).val + (p 7).val = 12 := by
  refine ⟨TripleCopyBarrier.score, rfl, by decide, by decide, by decide, by decide,
    ⟨TripleCopyBarrier.left, TripleCopyBarrier.right, by decide, by decide⟩, ?_⟩
  rintro ⟨p,h2,h6,_,h12⟩
  have neq (i j : Fin 8) (h : i ≠ j) : p i ≠ p j := p.injective.ne h
  have l := neq 0 1 (by decide)
  have r := neq 6 7 (by decide)
  have m := neq 2 3 (by decide)
  have L : (p 0 = 0 ∧ p 1 = 2) ∨ (p 0 = 2 ∧ p 1 = 0) := by omega
  have R : (p 6 = 5 ∧ p 7 = 7) ∨ (p 6 = 7 ∧ p 7 = 5) := by omega
  have avoid (i : Fin 8) (a : i ≠ 0) (b : i ≠ 1) (c : i ≠ 6) (d : i ≠ 7) :
      p i ≠ 0 ∧ p i ≠ 2 ∧ p i ≠ 5 := by
    have := neq i 0 a
    have h1 := neq i 1 b
    have h2' := neq i 6 c
    have h3 := neq i 7 d
    omega
  have h := avoid 2 (by decide) (by decide) (by decide) (by decide)
  have h' := avoid 3 (by decide) (by decide) (by decide) (by decide)
  omega
