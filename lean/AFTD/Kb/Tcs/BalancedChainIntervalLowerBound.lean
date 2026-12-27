import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainSeparatorGrid
import AFTD.Kb.Tcs.BalancedChainSeparatorNesting

/-!
# balanced_chain_interval_lower_bound

Topic: combinatorics   Node: ed307b0ddf17

Provenance: original. Related work: OP-4444, arXiv:2612.39219 §7. Interval systems are Definition 11 in https://doi.org/10.4230/LIPIcs.CCC.2026.22, with a logarithmic interval upper bound in Theorem 12. For a cyclic single interval see arXiv:2612.30968. The repeated bridges in experiment 80842 motivated the multiscale construction.

Let m,s,d be natural numbers with s positive and d greater than (4m+1) times s times ((4m+6)(2m+1)+1) raised to the power 2m+1. There is a set Y of d labels among the natural numbers 0 through 2d−1 with the following property. There is no inclusion-monotone sequence A indexed by all natural numbers of finite sets of naturals ending at time 2d with the set of labels, such that for every i from zero through 2d inclusive the set A(i) has size i, twice its intersection size with Y differs from i by at most s, and it is a union of at most m half-open intervals with natural endpoints. The intervals can change at each step.
-/

open Finset
set_option maxHeartbeats 700000 in

theorem balanced_chain_interval_lower_bound (m s d : ℕ) (hs : 0 < s)
    (hd : (4*m+1) * (s * ((4*m+6)*(2*m+1)+1)^(2*m+1)) < d) :
    ∃ Y ⊆ range (2*d), Y.card = d ∧
      ¬ ∃ A : ℕ → Finset ℕ, Monotone A ∧ A (2*d) = range (2*d) ∧
        ∀ i, i ≤ 2*d → (A i).card = i ∧
          i ≤ 2 * (A i ∩ Y).card + s ∧ 2 * (A i ∩ Y).card ≤ i + s ∧
          ∃ W : Finset (ℕ × ℕ), W.card ≤ m ∧
            ∀ x, x ∈ A i ↔ ∃ p ∈ W, p.1 ≤ x ∧ x < p.2 := by
  classical
  let Q := 2*m
  let K := (2*Q+6)*(Q+1)+1
  obtain ⟨f,hf,hbound,hg⟩ :=
    balanced_chain_separator_grid Q (2*Q+6) K rfl rfl s hs
  have sub : (range d).image f ⊆ range (2*d) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hx
    have := hbound x
    exact mem_range.mpr (by omega)
  refine ⟨(range d).image f, sub, by rw [card_image_of_injective _ hf.injective,card_range], ?_⟩
  rintro ⟨A,ha,hend,h⟩
  have small (i : ℕ) : ∃ C : Finset ℕ, i ≤ 2*d → C.card ≤ Q ∧
      ∀ x y : ℕ, x ≤ y → (∀ c ∈ C, c < x ∨ y ≤ c) → (x ∈ A i ↔ y ∈ A i) := by
    by_cases hi : i ≤ 2*d
    · obtain ⟨W,hw,rep⟩ := (h i hi).2.2.2
      let L := fun p : ℕ × ℕ => p.1-1
      let R := fun p : ℕ × ℕ => p.2-1
      refine ⟨W.image L ∪ W.image R,fun _ => ⟨?_,?_⟩⟩
      · have := card_union_le (W.image L) (W.image R)
        have := card_image_le (s := W) (f := L)
        have := card_image_le (s := W) (f := R)
        unfold Q
        omega
      · intro x y le gap
        rw [rep,rep]
        constructor
        · rintro ⟨p,hp,h₁,h₂⟩
          have g := gap (R p) (mem_union_right _ (mem_image_of_mem R hp))
          unfold R at g
          exact ⟨p,hp,by omega,by omega⟩
        · rintro ⟨p,hp,h₁,h₂⟩
          have g := gap (L p) (mem_union_left _ (mem_image_of_mem L hp))
          unfold L at g
          exact ⟨p,hp,by omega,by omega⟩
    · exact ⟨∅,fun he => (hi he).elim⟩
  choose C hC using small
  exact balanced_chain_separator_nesting Q K s d (Nat.succ_pos _) hs f hf hg A C ha
    (fun i hi => (h i hi).1) (fun i hi => ⟨(h i hi).2.1,(h i hi).2.2.1⟩)
    hC (by unfold K Q; rw [show 2*(2*m) = 4*m by omega]; exact hd) (hend.symm ▸ sub)
