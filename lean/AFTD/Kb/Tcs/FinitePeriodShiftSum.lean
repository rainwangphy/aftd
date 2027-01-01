import AFTD.Prelude

/-!
# finite_period_shift_sum

Topic: graphs   Node: 1779a14007f2

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

If a predicate on natural numbers is constant on each residue class modulo D, its number of successes on D consecutive natural numbers is independent of the start.
-/

theorem finite_period_shift_sum {D : ℕ}
    (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ i j : ℕ, i ≡ j [MOD D] → (P i ↔ P j)) (t : ℕ) :
    (∑ i ∈ Finset.range D, if P (t+i) then 1 else 0) =
      ((Finset.range D).filter P).card := by
  let f : ℕ → ℕ := fun i => if P i then 1 else 0
  have shift (i : ℕ) : f (D+i) = f i := by
    simp only [f,hp (D+i) i Nat.add_modEq_left]
  have h₁ := Finset.sum_range_add f t D
  have h₂ := Finset.sum_range_add f D t
  rw [add_comm D t] at h₂
  simp only [shift] at h₂
  have eq : (∑ i ∈ Finset.range D, f (t+i)) = ∑ i ∈ Finset.range D, f i := by
    omega
  simpa only [f, Finset.sum_boole, Nat.cast_id] using eq
