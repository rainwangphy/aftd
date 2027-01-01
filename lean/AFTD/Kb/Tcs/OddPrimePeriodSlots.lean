import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePeriodProductEstimate

/-!
# odd_prime_period_slots

Topic: graphs   Node: 806df64aa2cb

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let Γ consist of pairwise disjoint finite sets P of primes and let D be a positive integer divisible by all their products u(P). The count of i in [0,n) such that i+1 is divisible by some u(P) differs by at most D from n·(1−∏ₚ(1−1/u(P))).
-/

theorem odd_prime_period_slots (Γ : Finset (Finset ℕ)) (pr : ∀ P ∈ Γ, ∀ p ∈ P, p.Prime)
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q) (D : ℕ) (hD : 0 < D)
    (dvd : ∀ P ∈ Γ, (∏ p ∈ P,p) ∣ D) (n : ℕ) :
    let U := fun P : Finset ℕ => ∏ p ∈ P,p
    |(((Finset.range n).filter (fun i => ∃ P ∈ Γ, U P ∣ i+1)).card : ℝ) -
      n*(1 - ∏ P ∈ Γ, (1-1/(U P:ℝ)))| ≤ D := by
  intro U
  let F := fun (P : Finset ℕ) (i : ℕ) => U P ∣ i+1
  have pos (P : Finset ℕ) (hp : P ∈ Γ) : 0 < U P := Finset.prod_pos fun p h => (pr P hp p h).pos
  have cop (P : Finset ℕ) (hp : P ∈ Γ) (Q : Finset ℕ) (hq : Q ∈ Γ) (ne : P ≠ Q) :
      (U P).Coprime (U Q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p h
    apply Nat.coprime_prod_right_iff.mpr
    intro q k
    exact (Nat.coprime_primes (pr P hp p h) (pr Q hq q k)).mpr
      (by rintro rfl; exact Finset.disjoint_left.mp (dis P hp Q hq ne) h k)
  have eq : (∏ P ∈ Γ, (1-1/(U P:ℝ))) =
      ∏ P ∈ Γ, (1-(((Finset.range D).filter (F P)).card:ℝ)/D) := by
    apply Finset.prod_congr rfl
    intro P hp
    have dp : (0:ℝ) < D := by exact_mod_cast hD
    have up : (0:ℝ) < U P := by exact_mod_cast pos P hp
    dsimp only [F]
    rw [Nat.card_multiples]
    congr 1
    rw [div_eq_div_iff up.ne' dp.ne',one_mul,← Nat.cast_mul]
    exact_mod_cast (Nat.div_mul_cancel (dvd P hp)).symm
  rw [eq]
  exact finite_period_product_estimate Γ U F D hD pos dvd cop
    (fun _ _ _ _ h => (h.add_right 1).dvd_iff (dvd_refl _)) n
