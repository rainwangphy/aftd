import AFTD.Prelude
import AFTD.Kb.Tcs.Vertices

/-!
# two_level_three_draw_prefix_relation

Topic: combinatorics   Node: caae04d13df8

Provenance: helper lemma. Finite equality-pattern obstruction for the one-extra-record approach to arXiv:2612.02091v1, Conjecture 4.4.

For four terminal groups of sizes one, two, three and four, anchored ordered three-draw group-pattern counts obey the coefficient relation (1,-3,3,-1) for every pair of prefix hull sizes. The abstract counts are defined directly from the groups; a separate geometry bridge would be needed to use this as a statement about graph hulls.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
open Finset

namespace TwoLevelPrefixCounterexample

/-- A two-level core has terminal groups of sizes one, two, three, and four. -/
def group (i : Fin 10) : Fin 4 :=
  if i.val < 1 then 0 else if i.val < 3 then 1 else if i.val < 6 then 2 else 3

def anchor (i : Fin 4) : Fin 10 :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 6

/-- Prefix hull sizes in vertices for three distinct terminals. -/
def pairSize (a b : Fin 10) : ℕ := if group a = group b then 3 else 5

def tripleSize (a b c : Fin 10) : ℕ :=
  if group a = group b ∧ group a = group c then 4
  else if group a ≠ group b ∧ group a ≠ group c ∧ group b ≠ group c then 7
  else 6

def column (i : Fin 4) (d h : ℕ) : ℕ :=
  ((univ : Finset (Fin 10 × Fin 10)).filter fun bc =>
    bc.1 ≠ anchor i ∧ bc.2 ≠ anchor i ∧ bc.1 ≠ bc.2 ∧
    pairSize (anchor i) bc.1 = d ∧ tripleSize (anchor i) bc.1 bc.2 = h).card

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem table :
    (column 0 3 4, column 1 3 4, column 2 3 4, column 3 3 4) = (0,0,2,6) ∧
    (column 0 3 6, column 1 3 6, column 2 3 6, column 3 3 6) = (0,8,14,18) ∧
    (column 0 5 6, column 1 5 6, column 2 5 6, column 3 5 6) = (20,26,28,26) ∧
    (column 0 5 7, column 1 5 7, column 2 5 7, column 3 5 7) = (52,38,28,22) := by
  decide

end TwoLevelPrefixCounterexample

open TwoLevelPrefixCounterexample in
theorem two_level_three_draw_prefix_relation (d h : ℕ) :
    column 0 d h + 3 * column 2 d h = 3 * column 1 d h + column 3 d h := by
  by_cases hd3 : d = 3
  · subst d
    by_cases hh4 : h = 4
    · subst h; have ht := table; simp only [Prod.mk.injEq] at ht; omega
    by_cases hh6 : h = 6
    · subst h; have ht := table; simp only [Prod.mk.injEq] at ht; omega
    have hz : ∀ i, column i 3 h = 0 := by
      intro i
      unfold column
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro bc _ hb
      simp only [pairSize, tripleSize] at hb
      split at hb <;> (try split at hb) <;> (try split at hb) <;> simp_all
    simp [hz]
  · by_cases hd5 : d = 5
    · subst d
      by_cases hh6 : h = 6
      · subst h; have ht := table; simp only [Prod.mk.injEq] at ht; omega
      by_cases hh7 : h = 7
      · subst h; have ht := table; simp only [Prod.mk.injEq] at ht; omega
      have hz : ∀ i, column i 5 h = 0 := by
        intro i
        unfold column
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro bc _ hb
        simp only [pairSize, tripleSize] at hb
        split at hb <;> (try split at hb) <;> (try split at hb) <;> simp_all
      simp [hz]
    · have hz : ∀ i, column i d h = 0 := by
        intro i
        unfold column
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro bc _ hb
        simp only [pairSize] at hb
        split at hb <;> simp_all
      simp [hz]
