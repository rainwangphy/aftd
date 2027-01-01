import AFTD.Prelude

/-!
# finite_sieve_error

Topic: graphs   Node: 8f0e70d9ef3a

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

Let P be a finite set of primes coprime to a natural k. A real function E of an integer and a finite set of naturals satisfies E(1,∅)=0 and E(d,T∪{p})=E(d,T)−E(dp,T)/p when T ⊆ P, p in P outside T and d coprime to p. Suppose |E(d,∅)| ≤ C log d for d ≥ 2 coprime to k, C ≥ 0, with stronger bounds ε log p on P. Then |E(1,P)| ≤ (ε+C(∏(1+1/p)−1))∑(log p)/p, both product and sum over P.
-/

open Finset in
theorem finite_sieve_error (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (E : ℕ → Finset ℕ → ℝ) (k : ℕ) (cop : ∀ p ∈ P, k.Coprime p)
    (C ε : ℝ) (hc : 0 ≤ C)
    (base : ∀ d : ℕ, 2 ≤ d → k.Coprime d → |E d ∅| ≤ C*Real.log d)
    (small : ∀ p ∈ P, |E p ∅| ≤ ε*Real.log p)
    (zero : E 1 ∅ = 0)
    (step : ∀ D : Finset ℕ, D ⊆ P → ∀ p ∈ P, p ∉ D → ∀ d : ℕ, d.Coprime p →
      E d (insert p D) = E d D - E (d*p) D / p) :
    |E 1 P| ≤ (ε + C*((∏ p ∈ P, (1+1/(p:ℝ))) - 1)) *
      (∑ p ∈ P, Real.log p / p) := by
  let A := fun T : Finset ℕ => ∏ p ∈ T, (1+1/(p:ℝ))
  let U := fun T : Finset ℕ => ∑ p ∈ T, Real.log p / p
  have un (T : Finset ℕ) : 0 ≤ U T :=
    sum_nonneg fun _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have an (T : Finset ℕ) : 0 ≤ A T := by unfold A; positivity
  have each (T : Finset ℕ) (sub : T ⊆ P) (d : ℕ) (hd : 0 < d)
      (g : k.Coprime d) (f : ∀ p ∈ T, d.Coprime p) :
      |E d T| ≤ |E d ∅| + C*((A T-1)*Real.log d + A T * U T) := by
    induction T using Finset.induction_on generalizing d with
    | empty => simp [A,U]
    | @insert p T hp ih =>
      have ps := sub (mem_insert_self p T)
      have ts : T ⊆ P := fun _ h => sub (mem_insert_of_mem h)
      have pp := pr _ ps
      have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
      have dp := f _ (mem_insert_self p T)
      have fd (q : ℕ) (hq : q ∈ T) := f q (mem_insert_of_mem hq)
      have prod : ∀ q ∈ T, (d*p).Coprime q := by
        intro q hq
        have pq := (Nat.coprime_primes pp (pr _ (ts hq))).mpr (by rintro rfl; contradiction)
        exact (fd q hq).mul_left pq
      have gd := g.mul_right (cop _ ps)
      have b := base (d*p) (pp.two_le.trans (Nat.le_mul_of_pos_left _ hd)) gd
      have h := ih ts (d*p) (Nat.mul_pos hd pp.pos) gd prod
      have w : |E (d*p) T| ≤ C*A T*(Real.log d + Real.log p + U T) := by
        rw [Nat.cast_mul,Real.log_mul (by positivity) pos.ne'] at b h
        linarith only [b,h]
      have eqA : A (insert p T) = (1+1/(p:ℝ))*A T := prod_insert hp
      have eqU : U (insert p T) = Real.log p / p + U T := sum_insert hp
      rw [step T ts p ps hp d dp,eqA,eqU]
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_pos pos]
      refine (add_le_add (ih ts d hd g fd) (div_le_div_of_nonneg_right w pos.le)).trans ?_
      have z := mul_nonneg (mul_nonneg hc (an T)) (Real.log_natCast_nonneg p)
      field_simp
      linarith only [z]
  have main (T : Finset ℕ) (sub : T ⊆ P) :
      |E 1 T| ≤ (ε+C*(A T-1))*U T := by
    induction T using Finset.induction_on with
    | empty => simp [U,zero]
    | @insert p T hp ih =>
      have ps := sub (mem_insert_self p T)
      have ts : T ⊆ P := fun _ h => sub (mem_insert_of_mem h)
      have pp := pr _ ps
      have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
      have cp (q : ℕ) (hq : q ∈ T) : p.Coprime q :=
        (Nat.coprime_primes pp (pr _ (ts hq))).mpr (by rintro rfl; contradiction)
      have w := (each T ts _ pp.pos (cop _ ps) cp).trans (add_le_add (small _ ps) le_rfl)
      have eqA : A (insert p T) = (1+1/(p:ℝ))*A T := prod_insert hp
      have eqU : U (insert p T) = Real.log p / p + U T := sum_insert hp
      rw [step T ts p ps hp 1 (Nat.coprime_one_left _),one_mul,eqA,eqU]
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_pos pos]
      refine (add_le_add (ih ts) (div_le_div_of_nonneg_right w pos.le)).trans ?_
      have z := mul_nonneg (mul_nonneg hc (an T)) (Real.log_natCast_nonneg p)
      field_simp
      linarith only [z]
  exact main P (Finset.Subset.refl P)
