import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.RowEntropyDyadicSubset

/-!
# row_entropy_forbidden_patterns

Topic: graphs   Node: 92b193acc177

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Let strictly positive weights x indexed by an arbitrary type sum to one with the sum of x(i) log(2x(i)) converging to a nonnegative value. Let t be a positive upper bound and A a predicate on naturals with A(0) true, such that t/2^k occurs whenever A(k) holds. If A(1) holds then A(2) through A(5) are all false and A(6) and A(7) cannot both hold. Also A(2), A(4), A(6) cannot all hold.
-/

theorem row_entropy_forbidden_patterns {ι : Type} (x : ι → ℝ)
    (hx : ∀ i, 0 < x i) (sx : HasSum x 1)
    {a : ℝ} (da : HasSum (fun i => x i * Real.log (2*x i)) a) (ha : 0 ≤ a)
    (t : ℝ) (ht : 0 < t) (hm : ∀ i, x i ≤ t)
    (A : ℕ → Prop) (hA : ∀ k, A k → ∃ i, (2:ℝ)^k * x i = t) (a0 : A 0) :
    (A 1 → ¬A 2 ∧ ¬A 3 ∧ ¬A 4 ∧ ¬A 5 ∧ ¬(A 6 ∧ A 7)) ∧ ¬(A 2 ∧ A 4 ∧ A 6) := by
  have bad (S : Finset ℕ) (h : ∀ k ∈ S, A k) :=
    row_entropy_dyadic_subset x hx sx da ha t ht hm S (fun k hk => hA k (h k hk))
  constructor
  · intro a1
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a2
      have h := bad {0,1,2} (by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl <;> assumption)
      norm_num [Finset.sum_insert] at h
      have hc := h (by num_ineq)
      num_ineq
    · intro a3
      have h := bad {0,1,3} (by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl <;> assumption)
      norm_num [Finset.sum_insert] at h
      have hc := h (by num_ineq)
      num_ineq
    · intro a4
      have h := bad {0,1,4} (by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl <;> assumption)
      norm_num [Finset.sum_insert] at h
      have hc := h (by num_ineq)
      num_ineq
    · intro a5
      have h := bad {0,1,5} (by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl <;> assumption)
      norm_num [Finset.sum_insert] at h
      have hc := h (by num_ineq)
      num_ineq
    · rintro ⟨a6,a7⟩
      have h := bad {0,1,6,7} (by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl <;> assumption)
      norm_num [Finset.sum_insert] at h
      have hc := h (by num_ineq)
      num_ineq
  · rintro ⟨a2,a4,a6⟩
    have h := bad {0,2,4,6} (by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> assumption)
    norm_num [Finset.sum_insert] at h
    have hc := h (by num_ineq)
    num_ineq
