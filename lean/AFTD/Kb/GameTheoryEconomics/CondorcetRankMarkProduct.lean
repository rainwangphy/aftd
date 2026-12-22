import AFTD.Prelude

/-!
# condorcet_rank_mark_product

Topic: social_choice   Node: 33c97a50c276

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

Any finite nonempty set of labels admits an electorate on a nonzero multiple of N voters with N uniform marks per label. Each mark can be reset, and resets of distinct marks commute. Summation over voters and all choices of a reset averages to N times the sum over voters.
-/

open Finset
set_option maxHeartbeats 1600000

theorem condorcet_rank_mark_product
    (A : Type) [Fintype A] [Nonempty A] (N : ℕ) (hN : 0 < N) :
    ∃ c : ℕ, 0 < c ∧
    ∃ (mark : A → Fin (N*c) → Fin N) (put : A → Fin (N*c) → Fin N → Fin (N*c)),
      (∀ a v i, mark a (put a v i) = i) ∧
      (∀ a v, put a v (mark a v) = v) ∧
      (∀ a v i j, put a (put a v i) j = put a v j) ∧
      (∀ a b, b ≠ a → ∀ v i, mark a (put b v i) = mark a v) ∧
      (∀ a b, b ≠ a → ∀ v i j, put a (put b v i) j = put b (put a v j) i) ∧
      (∀ a, ∀ f : Fin (N*c) → ℕ, (∑ v, ∑ i, f (put a v i)) = N * ∑ v, f v) := by
  classical
  let c := N^(Fintype.card A - 1)
  have size : Fintype.card (A → Fin N) = N*c := by
    rw [Fintype.card_fun,Fintype.card_fin]
    unfold c
    rw [← pow_succ',Nat.sub_add_cancel (Fintype.card_pos (α:=A))]
  let e := Fintype.equivFinOfCardEq size
  let mark (a : A) (v : Fin (N*c)) := e.symm v a
  let put (a : A) (v : Fin (N*c)) (i : Fin N) := e (Function.update (e.symm v) a i)
  have h1 (a v i) : mark a (put a v i) = i := by simp [mark,put]
  have h2 (a v) : put a v (mark a v) = v := by simp [mark,put]
  have h3 (a v i j) : put a (put a v i) j = put a v j := by simp [put]
  refine ⟨c,pow_pos hN _,mark,put,h1,h2,h3,?_,?_,?_⟩
  · intro a b hb v i
    simp [mark,put,hb.symm]
  · intro a b hb v i j
    simp only [put,Equiv.symm_apply_apply]
    apply congrArg e
    funext x
    by_cases ha : x = a
    · simp [ha,hb.symm]
    by_cases h : x = b
    · simp [h,hb]
    simp [ha,h]
  · intro a f
    let g : Fin (N*c) × Fin N → Fin (N*c) × Fin N := fun p => (put a p.1 p.2,mark a p.1)
    have invol : Function.Involutive g := by
      rintro ⟨v,i⟩
      simp [g,h1,h2,h3]
    let perm : Equiv.Perm (Fin (N*c) × Fin N) := ⟨g,g,invol,invol⟩
    have h := Equiv.sum_comp perm (fun p => f p.1)
    change (∑ p : Fin (N*c) × Fin N, f (put a p.1 p.2)) =
      (∑ p : Fin (N*c) × Fin N, f p.1) at h
    simpa [Fintype.sum_prod_type,← Finset.mul_sum] using h
