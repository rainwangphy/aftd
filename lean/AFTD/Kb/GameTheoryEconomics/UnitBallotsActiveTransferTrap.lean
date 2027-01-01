import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# unit_ballots_active_transfer_trap

Topic: social_choice   Node: 2624b00f15e3

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1. Experiments 99445, 99446 and 99463 on split-vote transfers. Ranks count opponents below a candidate.

There are two three-ballot profiles P and Q of eighteen candidates with every pair split two to one. P has a unique maximum total 30 at x and a unique minimum 21 at y. Q transfers one point from x to y and has all totals strictly between 21 and 30. Mark x in P or y in the rank-reversed P. After any number of moves there is still a total of 21. A move can change the mark to a tied total, pass one point from the marked candidate by swapping it with its immediate follower in a ballot when another voter also prefers the marked candidate and mark the recipient, or interchange two candidates adjacent in opposite directions on two ballots in both of them, keeping the mark.
-/

namespace UnitBallotActive

/-- Rows are candidates, columns are ballots, and a larger rank is preferred. -/
abbrev Profile (n : ℕ) := Fin n → Fin 3 → Fin n

abbrev Marked (n : ℕ) := Profile n × Fin n

/-- Each column is injective, hence a permutation, and each ordered pair
of distinct candidates has a voter preferring the first. -/
def IsUnitProfile {n : ℕ} (P : Profile n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (∀ v, P i v ≠ P j v) ∧ (∃ v, P j v < P i v)

def trapPoints {n : ℕ} (P : Profile n) (i : Fin n) : ℕ :=
  (P i 0).val + (P i 1).val + (P i 2).val

def reverseRanks {n : ℕ} (P : Profile n) : Profile n :=
  fun i v => Fin.rev (P i v)

def exchange {n : ℕ} (P : Profile n) (i j : Fin n) (v : Fin 3) : Profile n :=
  fun k w => if w ≠ v then P k w else
    if k = i then P j w else if k = j then P i w else P k w

/-- In column v, i is immediately above j and another voter also prefers i. -/
def CanPass {n : ℕ} (P : Profile n) (i j : Fin n) (v : Fin 3) : Prop :=
  (P i v).val = (P j v).val + 1 ∧ ∃ w, w ≠ v ∧ P j w < P i w

/-- Change the active candidate to one tied with it, pass a point from
the active candidate along an adjacent majority comparison, or swap two
candidates in two columns where they are adjacent in opposite orders. -/
def Move {n : ℕ} (S T : Marked n) : Prop :=
  (∃ j, trapPoints S.1 j = trapPoints S.1 S.2 ∧ T = (S.1, j)) ∨
  (∃ j v, CanPass S.1 S.2 j v ∧ T = (exchange S.1 S.2 j v, j)) ∨
  (∃ i j v w, (S.1 i v).val = (S.1 j v).val + 1 ∧
    (S.1 j w).val = (S.1 i w).val + 1 ∧
    T = (exchange (exchange S.1 i j v) i j w, S.2))

private def trapInput : Profile 18 := ![
  ![15,15,0], ![14,0,10], ![0,14,8], ![1,6,15], ![4,4,14], ![5,1,16],
  ![6,9,12], ![7,7,13], ![8,5,11], ![9,12,6], ![10,10,4], ![11,8,5],
  ![12,16,1], ![13,13,3], ![16,11,2], ![17,3,9], ![3,17,7], ![2,2,17]]

private def trapTarget : Profile 18 := ![
  ![9,3,17], ![11,0,13], ![15,2,5], ![3,9,10], ![4,10,8], ![7,13,2],
  ![0,11,16], ![1,12,14], ![12,1,11], ![5,16,6], ![16,5,3], ![17,6,1],
  ![10,4,15], ![13,7,9], ![14,8,7], ![2,15,12], ![6,17,4], ![8,14,0]]

-- In either direction only two first passes are possible. The other two
-- marked states are the results of those passes.
private def active (rev : Bool) (k : Fin 3) : Fin 18 :=
  if rev then (![17,16,15] : Fin 3 → Fin 18) k else (![0,1,2] : Fin 3 → Fin 18) k

private def trapState (rev : Bool) (k : Fin 3) : Marked 18 :=
  let P := if rev then reverseRanks trapInput else trapInput
  let T := if k = 0 then P else
    exchange P (active rev 0) (active rev k) (if k = 1 then 0 else 1)
  (T, active rev k)

private lemma noTie : ∀ (r : Bool) (k : Fin 3) (i : Fin 18),
    trapPoints (trapState r k).1 i = trapPoints (trapState r k).1 (trapState r k).2 →
      i = (trapState r k).2 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma noNeutral : ∀ (r : Bool) (k : Fin 3) (i j : Fin 18),
    ¬ ((∃ v, ((trapState r k).1 i v).val = ((trapState r k).1 j v).val + 1) ∧
       (∃ w, ((trapState r k).1 j w).val = ((trapState r k).1 i w).val + 1)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma passes : ∀ (r : Bool) (k : Fin 3) (j : Fin 18) (v : Fin 3),
    CanPass (trapState r k).1 (trapState r k).2 j v →
      ∃ l : Fin 3, j = (trapState r l).2 ∧ ∀ i w,
        exchange (trapState r k).1 (trapState r k).2 j v i w = (trapState r l).1 i w := by
  unfold CanPass
  decide +kernel

private lemma closed (r : Bool) (k : Fin 3) (T : Marked 18)
    (h : Move (trapState r k) T) : ∃ l, T = trapState r l := by
  unfold Move at h
  rcases h with ⟨j, ht, rfl⟩ | ⟨j, v, hp, rfl⟩ | ⟨i, j, v, w, hv, hw, _⟩
  · exact ⟨k, Prod.ext rfl (noTie r k j ht)⟩
  · obtain ⟨l, hj, he⟩ := passes r k j v hp
    exact ⟨l, Prod.ext (funext fun i => funext (he i)) hj⟩
  · exact (noNeutral r k i j ⟨⟨v, hv⟩, ⟨w, hw⟩⟩).elim

private lemma stuck (r : Bool) (T : Marked 18)
    (h : Relation.ReflTransGen Move (trapState r 0) T) :
    ∃ i, trapPoints T.1 i = 21 := by
  have keep : ∃ k, T = trapState r k := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ step ih =>
      obtain ⟨k, rfl⟩ := ih
      exact closed r k _ step
  have low : ∀ (b : Bool) (k : Fin 3), ∃ i, trapPoints (trapState b k).1 i = 21 := by
    decide +kernel
  obtain ⟨k, rfl⟩ := keep
  exact low r k

end UnitBallotActive
open UnitBallotActive

theorem unit_ballots_active_transfer_trap :
    ∃ (P Q : Profile 18) (x y : Fin 18),
      IsUnitProfile P ∧ IsUnitProfile Q ∧ x ≠ y ∧
      trapPoints P x = 30 ∧ trapPoints P y = 21 ∧
      (∀ i, i ≠ x → trapPoints P i < trapPoints P x) ∧
      (∀ i, i ≠ y → trapPoints P y < trapPoints P i) ∧
      (∀ i, trapPoints Q i + (if i = x then 1 else 0) =
        trapPoints P i + (if i = y then 1 else 0)) ∧
      (∀ i, 21 < trapPoints Q i ∧ trapPoints Q i < 30) ∧
      (∀ T, Relation.ReflTransGen Move (P, x) T → ∃ i, trapPoints T.1 i = 21) ∧
      (∀ T, Relation.ReflTransGen Move (reverseRanks P, y) T →
        ∃ i, trapPoints T.1 i = 21) := by
  refine ⟨trapInput, trapTarget, 0, 17, ?_, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, stuck false, stuck true⟩
  · unfold IsUnitProfile
    decide +kernel
  · unfold IsUnitProfile
    decide +kernel
