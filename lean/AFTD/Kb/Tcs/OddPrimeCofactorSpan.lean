import AFTD.Prelude

/-!
# odd_prime_cofactor_span

Topic: graphs   Node: 50d3beeb3a61

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let Y be a finite set of odd natural multiples of a natural t in a real interval [a,R], and assume a ≤ R + 2t. Then a + 2t·|Y| ≤ R + 2t.
-/

theorem odd_prime_cofactor_span {R : ℝ} {t : ℕ} (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, Odd y ∧ t ∣ y ∧ (y:ℝ) ≤ R)
    (a : ℝ) (ha : a ≤ R + 2*t) (lo : ∀ y ∈ Y, a ≤ y) :
    a + (Y.card:ℝ)*(2*t) ≤ R + 2*t := by
  revert a
  induction Y using Finset.induction_on_min with
  | empty => intro a ha _; simpa using ha
  | insert y Y first ih =>
    intro a ha lo
    have hn : y ∉ Y := fun hy => (first y hy).false
    have hy := Finset.mem_insert_self y Y
    have hrest (z : ℕ) (hz : z ∈ Y) := hY z (Finset.mem_insert_of_mem hz)
    have gap (z : ℕ) (hz : z ∈ Y) : (y:ℝ)+2*t ≤ z := by
      have lt := first z hz
      obtain ⟨oy,⟨u,rfl⟩,_⟩ := hY y hy
      obtain ⟨oz,⟨v,rfl⟩,_⟩ := hrest z hz
      have ou := Nat.odd_iff.mp (Nat.odd_mul.mp oy).2
      have ov := Nat.odd_iff.mp (Nat.odd_mul.mp oz).2
      have uv := Nat.lt_of_mul_lt_mul_left lt
      have step := Nat.mul_le_mul_left t (show u+2 ≤ v by omega)
      rw [Nat.mul_add,mul_comm t 2] at step
      exact_mod_cast step
    have est := ih hrest ((y:ℝ)+2*t) (by linarith only [(hY y hy).2.2]) gap
    rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith only [est,lo y hy]
