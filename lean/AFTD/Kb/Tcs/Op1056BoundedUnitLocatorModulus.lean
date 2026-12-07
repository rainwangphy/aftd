import AFTD.Prelude

/-!
# op1056_bounded_unit_locator_modulus

Topic: combinatorics   Node: f27d4826b862

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; elementary modulus choice for the unit-locator interpolation route.

For natural t and c with c at least two, there exists a modulus m between c and c+t! such that every positive integer less than t is coprime to m.
-/

theorem op1056_bounded_unit_locator_modulus (t c : ℕ) (hc : 2 ≤ c) :
    ∃ m : ℕ, c ≤ m ∧ m ≤ c+t.factorial ∧
      ∀ k : ℕ, 1 ≤ k → k < t → Nat.Coprime k m := by
  let L := t.factorial
  have pos : 0 < L := Nat.factorial_pos _
  let z := (c-2)/L+1
  have e := Nat.mod_add_div (c-2) L
  have r := Nat.mod_lt (c-2) pos
  refine ⟨1+L*z, ?_, ?_, ?_⟩
  · dsimp only [z]; rw [Nat.mul_add,Nat.mul_one]; omega
  · change 1+L*z ≤ c+L
    dsimp only [z]; rw [Nat.mul_add,Nat.mul_one]; omega
  · intro k hk hkt
    obtain ⟨u, hu⟩ := Nat.dvd_factorial hk (Nat.le_of_lt hkt)
    change Nat.Coprime k (1+t.factorial*z)
    rw [hu,Nat.mul_assoc,Nat.coprime_add_mul_left_right]
    simp
