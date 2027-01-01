import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphOutCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# fixed_rank_grouping_fails_at_twelve

Topic: social_choice   Node: 4b6b48996e71

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. This is a helper for a construction by assigning one low slot and a pair of other slots to each candidate, counting opponents ranked below.

The nondecreasing list consisting of four twos, two fives, three sevens and three nines occurs as a tournament outdegree sequence. There is no assignment of two ranks from zero to seven to each position i, counting from zero, using each rank three times and with pair sum equal to this score plus floor(i divided by three).
-/

namespace TripleTest

def score : Fin 12 → ℕ := fun i =>
  if i.val < 4 then 2 else if i.val < 6 then 5 else if i.val < 9 then 7 else 9

def wins : Fin 12 → Finset (Fin 12) :=
  ![{2,3},{0,4},{1,3},{1,4},{0,2,5,6,9},{0,1,2,3,6},{0,1,2,3,7,8,10},
    {0,1,2,3,4,5,11},{0,1,2,3,4,5,7},{0,1,2,3,5,6,7,8,10},
    {0,1,2,3,4,5,7,8,11},{0,1,2,3,4,5,6,8,9}]

def weight (i : Fin 8) : ℤ :=
  if i.val = 1 then -1 else if i.val % 3 = 1 then 2 else if i.val % 3 = 2 then -2 else 0

lemma dual (i : Fin 12) (a b : Fin 8)
    (s : a.val + b.val = score i + i.val / 3) :
    weight a + weight b ≤ (if i.val < 3 then -2 else 0) := by
  have h : (i.val < 3 ∧ a.val + b.val = 2) ∨
      (3 ≤ i.val ∧ (a.val+b.val)%3 = 0) := by
    unfold score at s
    split_ifs at s <;> omega
  unfold weight
  split_ifs <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma real : tournament_degree_vector_realizable 12 score := by
  let D : Digraph (Fin 12) := ⟨fun i j => j ∈ wins i⟩
  have ok : ∀ i, i ∉ wins i := by decide
  have o : ∀ i j, i ≠ j → (j ∈ wins i ↔ i ∉ wins j) := by decide
  refine ⟨D,⟨ok,o⟩,?_⟩
  have count : ∀ i, (wins i).card = score i := by decide
  intro i
  unfold digraph_out_count
  convert count i using 2
  ext j
  simp [D]

end TripleTest

open Finset in
theorem fixed_rank_grouping_fails_at_twelve :
    ∃ d : Fin 12 → ℕ, d = (fun i => if i.val < 4 then 2 else if i.val < 6 then 5 else if i.val < 9 then 7 else 9) ∧
    Monotone d ∧ tournament_degree_vector_realizable 12 d ∧
    ¬ ∃ a b : Fin 12 → Fin 8,
      (∀ i, (a i).val + (b i).val = d i + i.val / 3) ∧
      ∀ j, (∑ i, ((if a i = j then 1 else 0) + (if b i = j then 1 else 0))) = 3 := by
  refine ⟨TripleTest.score,rfl,?_,TripleTest.real,?_⟩
  · intro i j ij
    unfold TripleTest.score
    split_ifs <;> omega
  rintro ⟨a,b,s,t⟩
  have bd := sum_le_sum (s:=univ) (fun i _ => TripleTest.dual i (a i) (b i) (s i))
  have cap : (∑ i : Fin 12, (if i.val < 3 then (-2:ℤ) else 0)) = -6 := by decide
  have all : (∑ i : Fin 8, TripleTest.weight i) = -1 := by decide
  have per (i : Fin 12) : TripleTest.weight (a i) + TripleTest.weight (b i) =
      ∑ j : Fin 8, (↑((if a i = j then 1 else 0 : ℕ) + (if b i = j then 1 else 0)) : ℤ) * TripleTest.weight j := by
    simp [add_mul,sum_add_distrib]
  simp_rw [per] at bd
  rw [cap,sum_comm] at bd
  simp only [← sum_mul,← Nat.cast_sum,t,← mul_sum,all] at bd
  norm_num at bd
