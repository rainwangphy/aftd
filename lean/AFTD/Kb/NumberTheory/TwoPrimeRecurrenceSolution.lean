import AFTD.Prelude

/-!
# two_prime_recurrence_solution

Topic: elementary_number_theory   Node: fe413704497c

Provenance: helper lemma. arXiv:2612.28014, Section 3.2.2, equation (17)

Let R be a commutative ring and p, q ∈ R. If a 2D sequence c : ℕ → ℕ → R satisfies c(x+1, y+1) = p * c(x, y+1) + q * c(x+1, y) - p * q * c(x, y) for all x, y ≥ 0, then c(x, y) = p^x * c(0, y) + q^y * c(x, 0) - p^x * q^y * c(0, 0) for all x, y ≥ 0.
-/

/-- Resolution of the two-variable recurrence c(x+1, y+1) = p c(x, y+1) + q c(x+1, y) - pq c(x, y). -/
theorem two_prime_recurrence_solution {R : Type*} [CommRing R]
    (p q : R) (c : ℕ → ℕ → R)
    (hrec : ∀ x y, c (x + 1) (y + 1) = p * c x (y + 1) + q * c (x + 1) y - p * q * c x y) :
    ∀ x y, c x y = p ^ x * c 0 y + q ^ y * c x 0 - p ^ x * q ^ y * c 0 0 := by
  intro x
  induction x with
  | zero =>
      intro y
      ring
  | succ x ihx =>
      intro y
      induction y with
      | zero =>
          ring
      | succ y ihy =>
          rw [hrec x y, ihx (y + 1), ihy, ihx y]
          ring
