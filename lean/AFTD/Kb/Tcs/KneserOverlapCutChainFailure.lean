import AFTD.Prelude

/-!
# kneser_overlap_cut_chain_failure

Topic: combinatorics   Node: 177ec9618381

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

In the complementary-chain relaxation for k=8,s=2 with exclusive sizes seven and four shared positions, two explicit pairs of cutoff sequences satisfy unit-step monotonicity, complementary sums at least eight and swapped endpoint equalities. The two-chain cost is 48,608, strictly below twice each of the eight prefix miss counts.
-/

open Finset in
theorem kneser_overlap_cut_chain_failure :
    let f (i : ℕ) := 5 - (i - 2)
    let g (i : ℕ) := 3 + (i - 2)
    let t (i : ℕ) := 6 - min i 2
    let v (i : ℕ) := 4 + min i 2
    let amt (i a b c d : ℕ) :=
      (Nat.choose 4 i) * ∑ u ∈ range 8, if i+u ≤ 8 then
        let y := 8-(i+u)
        let h := (if u < a then Nat.choose 6 u else 0) +
          (if 1 ≤ u ∧ u+c ≤ 7 then Nat.choose 6 (u-1) else 0)
        h * Nat.choose 7 y * ((if y < b then 1 else 0) + (if y+d ≤ 7 then 1 else 0))
        else 0
    let val := ∑ i ∈ range 5, (amt i (f i) (t i) (g i) (v i) +
      amt (4-i) (g i) (v i) (f i) (t i))
    (∀ i ∈ range 4, f (i+1) ≤ f i ∧ f i ≤ f (i+1)+1 ∧ t (i+1) ≤ t i ∧ t i ≤ t (i+1)+1 ∧
      g i ≤ g (i+1) ∧ g (i+1) ≤ g i+1 ∧ v i ≤ v (i+1) ∧ v (i+1) ≤ v i+1) ∧
    (∀ i ∈ range 5, 8 ≤ f i + g i ∧ 8 ≤ t i + v i) ∧
    f 0 = g 4 ∧ f 4 = g 0 ∧ t 0 = v 4 ∧ t 4 = v 0 ∧
    val = 48608 ∧ ∀ a < 8, val < 2 * ((2*a+1).choose a * (17-2*a).choose (8-a) +
      (if 1 ≤ a then (2*a+1).choose (a-1) * (17-2*a).choose (9-a) else 0)) := by
  intro f g t v amt val
  unfold val amt f g t v
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
  intro a h
  interval_cases a <;> decide +kernel
