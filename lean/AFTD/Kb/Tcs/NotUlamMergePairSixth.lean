import AFTD.Prelude

/-!
# not_ulam_merge_pair_sixth

Topic: combinatorics   Node: 5acf343a768f

Provenance: helper lemma. IN-3974. Failed pair-projection reduction of the cross-fiber inequality for ulam_three_stability, OP-4544, Conjecture 1 in arXiv:2403.02276. Experiments 102133 and 102134. Disjointness of all three pair projections is a relaxation of having a common triple across opposite orders on the three lists.

It is false that the following statement holds for all two sets X,Y of interleavings of three lists of length two, encoded by lists of six natural numbers with exactly two appearances of each of 0, 1 and 2. Suppose that, for each h in {0,1,2}, the sets obtained from X and Y by deleting all copies of h in each list are disjoint. Then 36 times the product of their sizes is at most the square of the number of interleavings, namely binomial(6,2) times binomial(4,2), squared.
-/

theorem not_ulam_merge_pair_sixth :
    ¬ (∀ X Y : Finset (List ℕ),
      (∀ w ∈ X ∪ Y, w.length = 6 ∧ w.count 0 = 2 ∧ w.count 1 = 2 ∧ w.count 2 = 2) →
      (∀ h : ℕ, h < 3 → Disjoint (X.image (fun w => w.filter (· != h)))
        (Y.image (fun w => w.filter (· != h)))) →
      36 * X.card * Y.card ≤ (Nat.choose 6 2 * Nat.choose 4 2)^2) := by
  let X : Finset (List ℕ) := {[0,1,0,1,2,2],
    [0,1,0,2,1,2],
    [0,1,0,2,2,1],
    [0,1,1,0,2,2],
    [0,1,2,0,1,2],
    [0,1,2,0,2,1],
    [0,1,1,2,0,2],
    [0,1,2,1,0,2],
    [0,1,2,2,0,1],
    [0,1,1,2,2,0],
    [0,1,2,1,2,0],
    [0,1,2,2,1,0],
    [1,0,0,1,2,2],
    [1,0,0,2,1,2],
    [1,0,0,2,2,1],
    [1,0,2,0,1,2],
    [1,0,2,0,2,1],
    [1,0,2,2,0,1]}
  let Y : Finset (List ℕ) := {[2,0,0,1,1,2],
    [2,0,0,1,2,1],
    [2,0,0,2,1,1],
    [2,0,2,0,1,1],
    [2,2,0,0,1,1],
    [2,1,0,1,0,2],
    [2,1,0,1,2,0],
    [2,1,0,2,1,0],
    [2,1,1,0,0,2],
    [2,1,1,0,2,0],
    [2,1,2,0,1,0],
    [2,2,1,0,1,0],
    [2,1,1,2,0,0],
    [2,1,2,1,0,0],
    [2,2,1,1,0,0]}
  intro bound
  have words : ∀ w ∈ X ∪ Y, w.length = 6 ∧ w.count 0 = 2 ∧ w.count 1 = 2 ∧ w.count 2 = 2 := by
    unfold X Y
    decide
  have diff : ∀ h : ℕ, h < 3 → Disjoint (X.image (fun w => w.filter (· != h)))
        (Y.image (fun w => w.filter (· != h))) := by
    intro h hh
    unfold X Y
    interval_cases h <;> decide
  have bad := bound X Y words diff
  have sx : X.card = 18 := by unfold X; decide
  have sy : Y.card = 15 := by unfold Y; decide
  rw [sx,sy] at bad
  exact (by decide : ¬ 36 * 18 * 15 ≤ (Nat.choose 6 2 * Nat.choose 4 2)^2) bad
