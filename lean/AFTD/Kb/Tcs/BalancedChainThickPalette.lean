import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainDisjointBalls

/-!
# balanced_chain_thick_palette

Topic: combinatorics   Node: 44bc2676df16

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Part of the construction of the probability measure in balanced_chain_eight_rank_law.

Let n be positive and F a family of at most C n² subsets of n sites. There is a finite indexed collection of subsets with positive integer scales, at most C s^16 indices at each scale s. For 1≤s≤n, if the ball of symmetric difference radius n/(10^9 s) about a member A of F contains at least n²/s^16 members of F, some subset indexed at scale s differs from A at most at 2n/(10^9 s) sites.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_thick_net {n C s : ℕ} (np : 0 < n)
    (F : Finset (Finset (Fin n))) (size : F.card ≤ C*n^2) :
    ∃ N : Finset (Finset (Fin n)), N.card ≤ C*s^16 ∧
      ∀ A ∈ F, n^2 ≤ s^16 * (F.filter (fun B =>
        1000000000*s*((B \ A).card + (A \ B).card) ≤ n)).card →
      ∃ W ∈ N, 1000000000*s*(univ.filter (fun i => ¬ (i ∈ A ↔ i ∈ W))).card ≤ 2*n := by
  classical
  let B (A : Finset (Fin n)) := F.filter (fun X =>
    1000000000*s*((X \ A).card + (A \ X).card) ≤ n)
  let T := F.filter (fun A => n^2 ≤ s^16 * (B A).card)
  let r (A : Finset (Fin n)) := (B A).card - 1
  have eq (A) (ha : A ∈ T) : (B A).card = r A + 1 := by
    have hp : 0 < s^16 * (B A).card := (pow_pos np 2).trans_le (mem_filter.mp ha).2
    have := Nat.pos_of_mul_pos_left hp
    dsimp [r]
    omega
  obtain ⟨N,nt,small,cov⟩ := balanced_chain_disjoint_balls T F B r
    (fun _ _ => filter_subset _ _) eq
  refine ⟨N,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos np 2)
    calc
      _ = ∑ _A ∈ N, n^2 := by simp
      _ ≤ ∑ A ∈ N, s^16 * (r A + 1) := by
        apply sum_le_sum
        intro A ha
        rw [← eq A (nt ha)]
        exact (mem_filter.mp (nt ha)).2
      _ = s^16 * ∑ A ∈ N, (r A + 1) := (mul_sum ..).symm
      _ ≤ s^16 * (C*n^2) := Nat.mul_le_mul_left _ (small.trans size)
      _ = _ := by ring
  intro A ha hn
  obtain ⟨W,hw,_,X,hx,hy⟩ := cov A (mem_filter.mpr ⟨ha,hn⟩)
  refine ⟨W,hw,?_⟩
  have sub : univ.filter (fun i => ¬ (i ∈ A ↔ i ∈ W)) ⊆
      ((X \ A) ∪ (A \ X)) ∪ ((X \ W) ∪ (W \ X)) := by
    intro i
    simp only [mem_filter,mem_univ,mem_union,mem_sdiff]
    tauto
  have cc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  apply (Nat.mul_le_mul_left (1000000000*s) cc).trans
  rw [Nat.mul_add, two_mul]
  exact Nat.add_le_add (mem_filter.mp hx).2 (mem_filter.mp hy).2

open Finset in
set_option maxHeartbeats 1400000 in
theorem balanced_chain_thick_palette {n C : ℕ} (np : 0 < n)
    (F : Finset (Finset (Fin n))) (size : F.card ≤ C*n^2) :
    ∃ (ι : Type) (_i : Fintype ι) (_d : DecidableEq ι)
        (r : ι → ℕ) (W : ι → Finset (Fin n)),
      (∀ i, 0 < r i) ∧ (∀ s : ℕ, (univ.filter (fun i => r i = s)).card ≤ C*s^16) ∧
      ∀ s : ℕ, 0 < s → s ≤ n → ∀ A ∈ F, n^2 ≤ s^16 * (F.filter (fun B =>
        1000000000*s*((B \ A).card + (A \ B).card) ≤ n)).card →
      ∃ i, r i = s ∧ 1000000000*s*(univ.filter (fun j => ¬ (j ∈ A ↔ j ∈ W i))).card ≤ 2*n := by
  classical
  choose N bound near using fun s : ℕ => balanced_chain_thick_net (s := s) np F size
  let ι := (s : Fin n) × ↥(N (s.val+1))
  let r (i : ι) := i.1.val + 1
  let W (i : ι) := i.2.val
  refine ⟨ι,inferInstance,inferInstance,r,W,fun _ => Nat.succ_pos _,?_,?_⟩
  · intro s
    apply le_trans _ (bound s)
    apply card_le_card_of_injOn W
    · intro i hi
      have hs : i.1.val + 1 = s := (mem_filter.mp hi).2
      rw [← hs]
      exact i.2.property
    rintro ⟨a,x⟩ ha ⟨b,y⟩ hb he
    have h : a.val + 1 = b.val + 1 := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have : a = b := Fin.ext (Nat.succ.inj h)
    subst b
    have : x = y := Subtype.ext he
    subst y
    rfl
  intro s hs sn A ha hn
  obtain ⟨X,hx,he⟩ := near s A ha hn
  let a : Fin n := ⟨s-1,by omega⟩
  have eq : a.val + 1 = s := by dsimp [a]; omega
  exact ⟨⟨a,⟨X,by rw [eq]; exact hx⟩⟩,eq,he⟩
