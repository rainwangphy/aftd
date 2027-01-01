import AFTD.Prelude

/-!
# res_split_merge_leaf_lower

Topic: proof_complexity   Node: d49789c5fdb0

Provenance: original. Related work: OP-4386, IN-3352. New bound on a restricted numerical recurrence inspired by the decomposition near Proposition 3.6 of arXiv:2612.38111, Section 3.2. Experiment 98049.

Let C be a table of natural numbers indexed by pairs of natural numbers. For every m and 1 ≤ t ≤ m require C(m,t) ≥ 1. Whenever additionally m ≥ 2 there must exist a ≥ b ≥ 1 with m = a+b for which C(m,t) is at least the sum from i = 0 through b of C(a,t−i), using truncated natural subtraction. For all natural k,m,t with 3^k ≤ t and t+3^k ≤ m+1, we have C(m,t) ≥ 3^(binom(k,2)).
-/

namespace SplitCost
open Finset

lemma block (f : ℕ → ℕ) (b j r D : ℕ) (last : j+r ≤ b+1)
    (good : ∀ i, j ≤ i → i < j+r → D ≤ f i) :
    r * D ≤ ∑ i ∈ range (b+1), f i := by
  let S := Finset.Ico j (j+r)
  have card : S.card = r := by simp [S]
  have sub : S ⊆ range (b+1) := by
    intro i hi
    have hh := (Finset.mem_Ico.mp hi).2
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ _ ∈ S, D := by simp [card]
    _ ≤ ∑ i ∈ S, f i := sum_le_sum fun i h =>
      good i (mem_Ico.mp h).1 (mem_Ico.mp h).2
    _ ≤ _ := sum_le_sum_of_subset sub

lemma amplify (C : ℕ → ℕ → ℕ)
    (branch : ∀ m t, 2 ≤ m → 1 ≤ t → t ≤ m → ∃ a b : ℕ, m = a+b ∧ 1 ≤ b ∧ b ≤ a ∧
      (∑ i ∈ range (b+1), C a (t-i)) ≤ C m t)
    (w D : ℕ) (hw : 1 ≤ w)
    (small : ∀ m t, w ≤ t → t+w ≤ m+1 → D ≤ C m t)
    (m t r : ℕ) (hr : 1 ≤ r) (rw' : r ≤ w)
    (lo : 2*w+r ≤ t+1) (hi : t+2*w+r ≤ m+2) : r*D ≤ C m t := by
  induction m using Nat.strong_induction_on generalizing t r with
  | h m ih =>
    obtain ⟨a,b,ab,pb,ba,c⟩ := branch m t (by omega) (by omega) (by omega)
    apply le_trans _ c
    by_cases enough : r ≤ b+1
    · let j := t+w-(a+1)
      apply block (fun i => C a (t-i)) b j r D (by dsimp [j]; omega)
      intro i li ui
      dsimp [j] at li ui
      exact small a (t-i) (by omega) (by omega)
    · have mul : r ≤ (b+1)*(r-b) := by
        have pos : 1 ≤ r-b := by omega
        calc
          r = b*1 + 1*(r-b) := by omega
          _ ≤ b*(r-b) + 1*(r-b) := Nat.add_le_add (Nat.mul_le_mul_left b (by omega)) le_rfl
          _ = _ := by ring
      apply le_trans (Nat.mul_le_mul_right D mul)
      rw [Nat.mul_assoc]
      apply block (fun i => C a (t-i)) b 0 (b+1) ((r-b)*D) (by omega)
      intro i _ ui
      exact ih a (by omega) (t-i) (r-b) (by omega) (by omega) (by omega) (by omega)

end SplitCost

open Finset in
/-- Lower bound on a recurrence for merging two unweighted threshold sums. At each nontrivial threshold allow a different bipartition and count only the shifted thresholds of the larger side. Even this cost is at least 3 to the power binom(k,2) at distance at least 3^k from both trivial thresholds. This does not bound arbitrary proof trees. -/
theorem res_split_merge_leaf_lower
    (C : ℕ → ℕ → ℕ)
    (unit : ∀ m t, 1 ≤ t → t ≤ m → 1 ≤ C m t)
    (branch : ∀ m t, 2 ≤ m → 1 ≤ t → t ≤ m → ∃ a b : ℕ, m = a+b ∧ 1 ≤ b ∧ b ≤ a ∧
      (∑ i ∈ range (b+1), C a (t-i)) ≤ C m t)
    (k m t : ℕ) (lo : 3^k ≤ t) (hi : t+3^k ≤ m+1) :
    3^(k.choose 2) ≤ C m t := by
  induction k generalizing m t with
  | zero =>
    simp only [pow_zero] at lo hi
    simpa using unit m t lo (by omega)
  | succ k ih =>
    have hw : 1 ≤ 3^k := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ] at lo hi
    rw [show (k+1).choose 2 = k + k.choose 2 from by
      simpa using Nat.choose_succ_succ k 1, pow_add]
    exact SplitCost.amplify C branch _ _ hw ih m t _ hw le_rfl (by omega) (by omega)
