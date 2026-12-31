import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrLivePairOverrun
import AFTD.Kb.Tcs.V

/-!
# ejr_live_pair_escape

Topic: social_choice   Node: 5d40875b1fad

Provenance: helper lemma. IN-3699, OP-22. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Exact pair purchase criterion in ejr_ranking_iff_shared. Experiments 96969, 96971–96973, 97108–97109, 97111–97112.

Use the EJRLiveStars profile of 11,260 voters in 80 nonempty ballot types. There are 24 indexed rows with two candidates shared by the H and B types of that row. Join each triple of B types to its own U by three candidates per edge. Join each pair of H types to its own X by three per edge. Join each X to its own Y by two candidates and pair the Y types with one per pair. Type weights for H, B, U, X, Y are 201, 101, 200, 100, 101. There are 222 candidates in these pools. A hit is one selected incident candidate. There is a monotone family of count vectors respecting capacities and costing at most k at each size k at most 222, meeting every capped pair claim and every singleton lower quota without any restriction on the order of purchases beyond monotonicity.
-/

open Finset EJRLiveStars EJRLiveStars.Pool EJRLiveStars.V
namespace EJRLiveStars

def seed (k : ℕ) : Row
  | hb _ => if k < 75 then 0 else if k < 114 then 1 else 2
  | bu i => if i.1 ≠ 0 then 0 else if k < 38 then 0 else if k < 75 then 1 else if k < 113 then 2 else 3
  | hx i => if k < 38 then 0 else if k < 113 then 1 else if i.2.1 = 0 then 2 else 1
  | yy _ => if k < 56 then 0 else 1
  | yx _ => 0

lemma seedMono : Monotone seed := by
  intro k l h e
  cases e <;> simp [seed] <;> split_ifs <;> omega

lemma seedBound (k : ℕ) (e : Pool) : seed k e ≤ cap e := by
  cases e <;> simp [seed,cap] <;> split_ifs <;> omega

lemma seedCover (k : ℕ) : due (seed k) k := by
  intro e
  rw [population]
  cases e with
  | hb i =>
    left
    simp only [first, marks, seed, cap, rate, weight, second]
    split_ifs <;> omega
  | bu i =>
    right
    simp [first, marks, seed, cap, rate, weight, second]
    split_ifs <;> omega
  | hx i =>
    right
    simp [first, marks, seed, cap, rate, weight, second, arm]
    split_ifs <;> omega
  | yx j =>
    right
    simp [first, marks, seed, cap, rate, weight, second, arm]
    split_ifs <;> omega
  | yy k =>
    left
    simp [first, marks, seed, cap, rate, weight, second]
    split_ifs <;> omega

lemma seedSingles (k : ℕ) (hk : k ≤ 222) (v : V) :
    k * weight v / totalWeight ≤ marks (seed k) v := by
  rw [population]
  cases v <;> simp [weight,marks,seed,arm] <;> split_ifs <;> omega

lemma seedCost (k : ℕ) : cost (seed k) ≤ k := by
  simp [cost, marks, seed, arm, I, K, J, L, Fintype.card_prod]
  split_ifs <;> omega

end EJRLiveStars

theorem ejr_live_pair_escape :
    ∃ x : ℕ → Row, Monotone x ∧ ∀ k ≤ 222, (∀ g, x k g ≤ cap g) ∧
      cost (x k) ≤ k ∧ due (x k) k ∧ ∀ v, k * EJRLiveStars.weight v / EJRLiveStars.totalWeight ≤ marks (x k) v := by
  exact ⟨seed, seedMono, fun k hk => ⟨seedBound k, seedCost k, seedCover k, seedSingles k hk⟩⟩
