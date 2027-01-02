import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairFromShifted
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rank_pair_exterior_repeat_obstruction

Topic: social_choice   Node: 516525f53122

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. The unique central slack-two cut reduction needs strictness. Counterexample to extending rank_pair_exterior_terminal to nondecreasing lists. Experiment 101834.

The list T=(3,3,3,6,8,9) of natural targets is nondecreasing, has total 32 and every proper nonempty prefix of length k has sum at least k(k−1)+3. After reducing the first entry by one and appending 11, the rank permutations P and Q on zero through six realize these sums with the extreme ranks joined. Yet T−1 cannot be paired on zero through four twice each together with an extra zero and a six, even with the pooled slots freely reassigned.
-/

open Finset
namespace RankTerminal

def T : Fin 6 → ℕ := ![3,3,3,6,8,9]

def left : Fin 7 → Fin 7 := ![0,3,2,1,4,6,5]
def right : Fin 7 → Fin 7 := ![2,0,1,5,4,3,6]

noncomputable def P : Equiv.Perm (Fin 7) := Equiv.ofBijective left
  (Finite.injective_iff_bijective.mp (fun {i j} => (show ∀ i j, left i = left j → i=j by decide +kernel) i j))

noncomputable def Q : Equiv.Perm (Fin 7) := Equiv.ofBijective right
  (Finite.injective_iff_bijective.mp (fun {i j} => (show ∀ i j, right i = right j → i=j by decide +kernel) i j))

def cost (r : ℕ) : ℤ := if r = 2 then 2 else if r = 1 ∨ r = 5 then 1 else 0

end RankTerminal

open RankTerminal

theorem rank_pair_exterior_repeat_obstruction :
    Monotone T ∧ (∀ k : Fin 6, 0 < k.val →
      2 * (∑ i ∈ Iio k, i.val) + 3 ≤ ∑ i ∈ Iio k, T i) ∧
    (∑ i, T i) = 32 ∧ RankShift.Joined P Q ∧
    (∀ i : Fin 6, (P i.castSucc).val + (Q i.castSucc).val +
      (if i.val = 0 then 1 else 0) = T i) ∧
    (P 6).val + (Q 6).val = 11 ∧
    ¬ ∃ C D : Fin 6 → ℕ, (∀ i, C i + D i + 1 = T i) ∧
      ∀ f : ℕ → ℤ, (∑ i, (f (C i) + f (D i))) =
        2 * (∑ j ∈ range 5, f j) + f 0 + f 6 := by
  refine ⟨?_,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,?_⟩
  · intro i j
    exact (show ∀ i j, i ≤ j → T i ≤ T j by decide +kernel) i j
  · intro a b lo hi R h
    rw [show a = 0 by omega, show b = 6 by omega]
    exact (show R 0 ↔ R 3 from (h 1).symm).trans (show R 3 ↔ R 6 from (h 5).symm)
  rintro ⟨C,D,row,stock⟩
  have bound : (∑ i : Fin 6, (if i.val < 3 then (2:ℤ) else if i.val = 3 then 1 else 0)) ≤
      ∑ i, (cost (C i) + cost (D i)) := by
    apply sum_le_sum
    intro i _
    have h := row i
    have small : (i.val < 3 → T i = 3) ∧ (i.val = 3 → T i = 6) := by
      exact (show ∀ j : Fin 6, (j.val < 3 → T j = 3) ∧ (j.val = 3 → T j = 6)
        by decide +kernel) i
    unfold cost
    split_ifs <;> omega
  rw [stock] at bound
  exact (show ¬(∑ i : Fin 6, (if i.val < 3 then (2:ℤ) else if i.val = 3 then 1 else 0)) ≤
    2 * (∑ j ∈ range 5, cost j) + cost 0 + cost 6 by decide +kernel) bound
