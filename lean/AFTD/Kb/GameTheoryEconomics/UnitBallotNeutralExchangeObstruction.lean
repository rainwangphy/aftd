import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable

/-!
# unit_ballot_neutral_exchange_obstruction

Topic: social_choice   Node: d1b81869a4bd

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Experiments 99763, 99765 and 99771. Obstruction to repairing an arbitrary exact profile.

For the fixed data of UnitNeutralWitness, scoreOrder is injective and neutralDegree along scoreOrder is nondecreasing. For every k in Fin 11 with positive value, the sum over the first k indices i of neutralDegree at scoreOrder i minus the index i is strictly positive in the integers. The sum of all neutralDegree values is 55. The degree vector neutralDegree is realizable by a tournament. At every x the Borda total of trapProfile equals 10 plus neutralDegree x, and that of unitExample equals the total of trapProfile. For each distinct x,y some voter prefers x to y in unitExample. For every x,y all voters prefer x to y in trapProfile if and only if x is 9 and y is 7. Whenever some voter ranks x immediately above y in trapProfile, some voter prefers y to x there. Both ProperCycle and DoubleSwitch are false of trapProfile.
-/

namespace UnitNeutralWitness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev Candidate := Fin 11
abbrev Voter := Fin 3
abbrev Profile := Voter → Equiv.Perm Candidate

private def fromTables (p q : Voter → Candidate → Candidate)
    (left : ∀ v x, q v (p v x) = x) (right : ∀ v x, p v (q v x) = x) :
    Profile := fun v =>
  { toFun := p v
    invFun := q v
    left_inv := left v
    right_inv := right v }

private def trapRanks : Voter → Candidate → Candidate :=
  ![![10,9,8,7,6,5,4,3,2,1,0],
    ![3,2,1,0,8,10,6,9,4,7,5],
    ![1,4,6,9,0,2,5,7,10,3,8]]

private def trapInverse : Voter → Candidate → Candidate :=
  ![![10,9,8,7,6,5,4,3,2,1,0],
    ![3,2,1,0,8,10,6,9,4,7,5],
    ![4,0,5,9,1,6,2,7,10,3,8]]

def trapProfile : Profile := fromTables trapRanks trapInverse (by decide) (by decide)

private def unitRanks : Voter → Candidate → Candidate :=
  ![![2,0,4,5,6,7,8,9,10,1,3],
    ![6,8,3,2,4,7,5,9,1,0,10],
    ![6,7,8,9,4,3,2,1,5,10,0]]

private def unitInverse : Voter → Candidate → Candidate :=
  ![![1,9,0,10,2,3,4,5,6,7,8],
    ![9,8,3,2,4,6,0,5,1,7,10],
    ![10,7,6,5,4,8,0,1,2,3,9]]

def unitExample : Profile := fromTables unitRanks unitInverse (by decide) (by decide)

def neutralDegree : Candidate → ℕ := ![6,5,5,4,6,3,5,1,4,9,7]
def scoreOrder : Candidate → Candidate := ![7,5,3,8,1,2,6,0,4,10,9]

private lemma strictScores :
    (∀ i j, scoreOrder i = scoreOrder j → i = j) ∧
    (∀ i j, i ≤ j → neutralDegree (scoreOrder i) ≤ neutralDegree (scoreOrder j)) ∧
    (∀ k : Candidate, 0 < k.val →
      0 < ∑ i : Candidate, if i.val < k.val then
        (neutralDegree (scoreOrder i) : ℤ) - i.val else 0) ∧
    (∑ i : Candidate, neutralDegree i) = 55 := by
  decide

private lemma exactTrap : ∀ x, borda_score 3 11 trapProfile x = 10 + neutralDegree x := by
  decide

private lemma exactUnit : ∀ x, borda_score 3 11 unitExample x = 10 + neutralDegree x := by
  decide

private lemma unitComparison : ∀ x y : Candidate, x ≠ y →
    ∃ v : Voter, unitExample v x < unitExample v y := by
  decide

private def unitWin (i j : Candidate) : Bool :=
  decide ((unitExample 0 i < unitExample 0 j ∧ unitExample 1 i < unitExample 1 j) ∨
    (unitExample 0 i < unitExample 0 j ∧ unitExample 2 i < unitExample 2 j) ∨
    (unitExample 1 i < unitExample 1 j ∧ unitExample 2 i < unitExample 2 j))

private lemma degreeRealizable : tournament_degree_vector_realizable 11 neutralDegree := by
  let D : Digraph Candidate := ⟨fun i j => unitWin i j = true⟩
  have diag : ∀ i, ¬ unitWin i i = true := by decide
  have opp : ∀ i j, i ≠ j → (unitWin i j = true ↔ ¬ unitWin j i = true) := by decide
  refine ⟨D, ⟨diag, opp⟩, ?_⟩
  have cnt : ∀ i, (Finset.univ.filter (fun j => unitWin i j = true)).card =
      neutralDegree i := by decide
  intro i
  unfold digraph_out_count
  convert cnt i using 2
  ext j
  simp [D]

private lemma oneUnanimous : ∀ x y : Candidate,
    (∀ v : Voter, trapProfile v x < trapProfile v y) ↔ (x = 9 ∧ y = 7) := by
  decide

private lemma noUnanimousAdjacent : ∀ (x y : Candidate) (v : Voter),
    (trapProfile v x).val + 1 = (trapProfile v y).val →
      ∃ w : Voter, trapProfile w y < trapProfile w x := by
  decide

/-- An exchange in two ballots preserves both scores only if the two
    candidates have equal sums of ranks in those ballots. -/
def DoubleSwitch (P : Profile) : Prop :=
  ∃ (x y : Candidate) (v w : Voter), x ≠ y ∧ v ≠ w ∧
    (P v x).val + (P w x).val = (P v y).val + (P w y).val

private lemma noDoubleSwitch : ¬ DoubleSwitch trapProfile := by
  unfold DoubleSwitch
  decide

def MajorityStep (P : Profile) (x y : Candidate) (v : Voter) : Prop :=
  (P v x).val + 1 = (P v y).val ∧ ∃ w : Voter, w ≠ v ∧ P w x < P w y

/-- An arbitrary successor map includes cyclic shifts of every positive
    length. The color is the ballot used on the outgoing edge. -/
def ProperCycle (P : Profile) : Prop :=
  ∃ (k : ℕ) (next : Fin (k+1) → Fin (k+1)) (x : Fin (k+1) → Candidate)
    (v : Fin (k+1) → Voter), ∀ i,
      v i ≠ v (next i) ∧ MajorityStep P (x i) (x (next i)) (v i)

/-- Potential indexed by the candidate and the ballot used to enter it. -/
def potential : Candidate → Voter → ℕ :=
  ![![3,1,4], ![2,4,5], ![5,3,5], ![4,7,6], ![6,5,7], ![0,0,0],
    ![7,6,1], ![1,5,2], ![5,2,3], ![6,7,6], ![7,7,7]]

private lemma certificate : ∀ (x y : Candidate) (v c : Voter),
    MajorityStep trapProfile x y v → c ≠ v → potential y v < potential x c := by
  unfold MajorityStep
  decide

private lemma noCycleOfPotential (P : Profile) (p : Candidate → Voter → ℕ)
    (hp : ∀ x y v c, MajorityStep P x y v → c ≠ v → p y v < p x c) :
    ¬ ProperCycle P := by
  rintro ⟨k, next, x, v, h⟩
  let f : Fin (k+1) → ℕ := fun i => p (x (next i)) (v i)
  obtain ⟨i, _, least⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have drop : f (next i) < f i :=
    hp _ _ _ _ (h (next i)).2 (h i).1
  exact (not_lt_of_ge (least (next i) (Finset.mem_univ _))) drop

private lemma noProperCycle : ¬ ProperCycle trapProfile :=
  noCycleOfPotential trapProfile potential certificate

end UnitNeutralWitness
open UnitNeutralWitness

theorem unit_ballot_neutral_exchange_obstruction :
    ((∀ i j, scoreOrder i = scoreOrder j → i = j) ∧
    (∀ i j, i ≤ j → neutralDegree (scoreOrder i) ≤ neutralDegree (scoreOrder j)) ∧
    (∀ k : Candidate, 0 < k.val →
      0 < ∑ i : Candidate, if i.val < k.val then
        (neutralDegree (scoreOrder i) : ℤ) - i.val else 0) ∧
    (∑ i : Candidate, neutralDegree i) = 55) ∧
    tournament_degree_vector_realizable 11 neutralDegree ∧
    (∀ x, borda_score 3 11 trapProfile x = 10 + neutralDegree x) ∧
    (∀ x, borda_score 3 11 unitExample x = borda_score 3 11 trapProfile x) ∧
    (∀ x y : Candidate, x ≠ y → ∃ v : Voter, unitExample v x < unitExample v y) ∧
    (∀ x y : Candidate, (∀ v : Voter, trapProfile v x < trapProfile v y) ↔ x = 9 ∧ y = 7) ∧
    (∀ (x y : Candidate) (v : Voter), (trapProfile v x).val + 1 = (trapProfile v y).val →
      ∃ w : Voter, trapProfile w y < trapProfile w x) ∧
    ¬ ProperCycle trapProfile ∧ ¬ DoubleSwitch trapProfile := by
  exact ⟨strictScores, degreeRealizable, exactTrap, fun x => (exactUnit x).trans (exactTrap x).symm,
    unitComparison, oneUnanimous, noUnanimousAdjacent, noProperCycle, noDoubleSwitch⟩
