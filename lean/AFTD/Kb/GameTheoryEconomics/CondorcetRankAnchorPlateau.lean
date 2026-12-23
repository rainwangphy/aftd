import AFTD.Prelude

/-!
# condorcet_rank_anchor_plateau

Topic: social_choice   Node: 8307a7851c73

Provenance: helper lemma. OP-4157, IN-2587. An adaptive alternative to the fixed fold for the four-seat election problem in https://hexagonmath.org/pdf/2611.00898v1. The shared-input obstruction and shifted rank model are described in state/campaigns/condorcet_four_tools/rank_transmission.md.

For a rank step, promote an input i to i+1 with probability q i, otherwise use independent fallback with cumulative probability b k through rank k. Suppose rank zero always promotes. At every k the output CDF through k depends only on the input masses from k upward exactly when at each k either the fallback never exceeds k or every lower input always promotes. Thus after repeated steps the conditional CDF can become constant across all sufficiently low values of a shared input.
-/

open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800

theorem condorcet_rank_anchor_plateau
    (n : ℕ) (q b : ℕ → ℝ) (start : q 0=1) :
    let out := fun (P : ℕ → ℝ) (k : ℕ) =>
      (∑ i ∈ Finset.range k, P i*q i) + (1-(∑ i ∈ Finset.range n, P i*q i))*b k
    (∀ k ≤ n, ∀ P Q : ℕ → ℝ, (∀ i < n, 0 ≤ P i) → (∀ i < n, 0 ≤ Q i) →
       (∑ i ∈ Finset.range n, P i)=1 → (∑ i ∈ Finset.range n, Q i)=1 →
       (∀ i < n, k ≤ i → P i=Q i) → out P k=out Q k) ↔
      ∀ k ≤ n, b k=1 ∨ ∀ i < k, q i=1 := by
  intro out
  constructor
  · intro h k kn
    by_cases bk : b k=1
    · exact Or.inl bk
    right
    intro i ik
    have ki : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ik
    have hn := ki.trans_le kn
    have ii := ik.trans_le kn
    let atom := fun a j : ℕ => if j=a then (1:ℝ) else 0
    have pos (a j) (_ : j < n) : 0 ≤ atom a j := by unfold atom; split <;> norm_num
    have full (a) (l : a < n) : (∑ j ∈ range n, atom a j) = 1 := by
      simp [atom,l]
    have wt (a m) (l : a < m) : (∑ j ∈ range m, atom a j*q j) = q a := by
      simp [atom,ite_mul,l]
    have g := h k kn (atom i) (atom 0) (pos i) (pos 0) (full i ii) (full 0 hn) (by
      intro j _ kj
      simp [atom,show j≠i by omega,show j≠0 by omega])
    unfold out at g
    rw [wt i k ik,wt 0 k ki,wt i n ii,wt 0 n hn,start] at g
    have l : (q i-1)*(b k-1)=0 := by linarith only [g]
    exact sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_right (sub_ne_zero.mpr bk))
  intro h k kn P Q _ _ ep eq same
  have e : (∑ i ∈ Ico k n, P i*q i) = ∑ i ∈ Ico k n, Q i*q i := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨a,c⟩ := mem_Ico.mp hi
    rw [same i c a]
  have step (R : ℕ → ℝ) : (∑ i ∈ range n, R i*q i) =
      (∑ i ∈ range k, R i*q i) + ∑ i ∈ Ico k n, R i*q i :=
    (sum_range_add_sum_Ico (fun i => R i*q i) kn).symm
  unfold out
  rw [step P,step Q,e]
  rcases h k kn with l|l
  · rw [l]
    ring
  have L (R : ℕ → ℝ) : (∑ i ∈ range k, R i*q i)=∑ i ∈ range k, R i := by
    refine sum_congr rfl fun i hi => ?_
    rw [l i (mem_range.mp hi),mul_one]
  have a : (∑ i ∈ Ico k n, P i) = ∑ i ∈ Ico k n, Q i :=
    sum_congr rfl fun i hi => same i (mem_Ico.mp hi).2 (mem_Ico.mp hi).1
  rw [←sum_range_add_sum_Ico P kn,a] at ep
  rw [←sum_range_add_sum_Ico Q kn] at eq
  rw [L P,L Q,show (∑ i ∈ range k, P i)=∑ i ∈ range k, Q i by linarith only [ep,eq]]
