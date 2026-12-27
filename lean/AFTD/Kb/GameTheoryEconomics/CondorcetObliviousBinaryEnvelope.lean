import AFTD.Prelude

/-!
# condorcet_oblivious_binary_envelope

Topic: social_choice   Node: a8df8b985309

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

Let a finite nonempty family of pairs of nondecreasing real sequences A_k,B_k on the natural numbers have the same pointwise sum u. Let nondecreasing P,Q satisfy u≤P+Q. At every index some A_k is at most P and some B_k is at most Q. Then u splits as X+Y with both sequences nondecreasing, X≤P and Y≤Q, and at each index X lies between two values of A at that index, inclusive.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_binary_envelope
    {K : Type} [Fintype K] [Nonempty K]
    (A B : K → ℕ → ℝ) (u P Q : ℕ → ℝ)
    (ma : ∀ k, Monotone (A k)) (mb : ∀ k, Monotone (B k))
    (mp : Monotone P) (mq : Monotone Q)
    (h : ∀ i k, A k i + B k i = u i)
    (cap : ∀ i, u i ≤ P i + Q i)
    (pa : ∀ i, ∃ k, A k i ≤ P i) (qb : ∀ i, ∃ k, B k i ≤ Q i) :
    ∃ X Y : ℕ → ℝ, Monotone X ∧ Monotone Y ∧
      (∀ i, X i + Y i = u i) ∧
      (∀ i, X i ≤ P i ∧ Y i ≤ Q i) ∧
      (∀ i, (∃ k, A k i ≤ X i) ∧ (∃ k, X i ≤ A k i)) := by
  classical
  let a (i : ℕ) := univ.inf' univ_nonempty (fun k => A k i)
  let b (j : ℕ) := u j - Q j
  let d (i : ℕ) : (range (i+1)).Nonempty := ⟨i,mem_range.mpr (Nat.lt_succ_self i)⟩
  let X (i : ℕ) := max (a i) ((range (i+1)).sup' (d i) b)
  have al (i k) : a i ≤ A k i :=
    inf'_le (fun k => A k i) (mem_univ k)
  have ae (i) : ∃ k, a i = A k i := by
    obtain ⟨k,_,hk⟩ := univ.exists_mem_eq_inf' univ_nonempty (fun k => A k i)
    exact ⟨k,hk⟩
  have ax (i) : a i ≤ X i := le_max_left _ _
  have bx {i j} (hj : j ≤ i) : u j - Q j ≤ X i :=
    (le_sup' b (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  have mu : Monotone u := by
    intro i j hij
    let k := Classical.arbitrary K
    rw [← h i k, ← h j k]
    exact add_le_add (ma k hij) (mb k hij)
  refine ⟨X,fun i => u i-X i,?_,?_,fun i => by ring,?_,?_⟩
  · intro i j hij
    obtain ⟨k,hk⟩ := ae j
    refine max_le ((al i k).trans ((ma k hij).trans (hk ▸ ax j))) ?_
    exact sup'_le _ _ fun l hl => bx ((Nat.le_of_lt_succ (mem_range.mp hl)).trans hij)
  · intro i j hij
    change u i-X i ≤ u j-X j
    suffices hj : X j ≤ X i + (u j-u i) by linarith only [hj]
    refine max_le ?_ (sup'_le _ _ ?_)
    · obtain ⟨k,hk⟩ := ae i
      linarith only [al j k,ax i,hk,h i k,h j k,mb k hij]
    · intro l hl
      unfold b
      rcases le_total l i with hl'|hl'
      · linarith only [bx hl',mu hij]
      · linarith only [bx (le_refl i),mq hl',mu (Nat.le_of_lt_succ (mem_range.mp hl))]
  · intro i
    obtain ⟨k,hk⟩ := pa i
    refine ⟨max_le ((al i k).trans hk) (sup'_le _ _ ?_),?_⟩
    · intro j hj
      unfold b
      linarith only [cap j, mp (Nat.le_of_lt_succ (mem_range.mp hj))]
    · linarith only [bx (le_refl i)]
  · intro i
    obtain ⟨k,hk⟩ := ae i
    obtain ⟨l,_,hl⟩ := univ.exists_mem_eq_inf' univ_nonempty (fun l => B l i)
    refine ⟨⟨k,hk ▸ ax i⟩,l,max_le (al i l) (sup'_le _ _ ?_)⟩
    intro j hj
    obtain ⟨z,hz⟩ := qb j
    have lj : B l i ≤ B z i := hl ▸ inf'_le (fun l => B l i) (mem_univ z)
    unfold b
    linarith only [hz,h j z,ma z (Nat.le_of_lt_succ (mem_range.mp hj)),lj,h i z,h i l]
