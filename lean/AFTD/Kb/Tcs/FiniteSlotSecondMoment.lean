import AFTD.Prelude

/-!
# finite_slot_second_moment

Topic: graphs   Node: 450d0b6bb8b7

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

For a natural M, a finite set of primes P and real weights w, let W count the integers in [1,M] divisible by a prime in P and m(p) = floor(M/p). Then (∑ w(p)m(p))² ≤ W(∑ w(p)²m(p) + 2∑_{p<r} w(p)w(r)m(pr)), with sums over P.
-/

theorem finite_slot_second_moment (M : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (pr : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, w p * ↑(M/p : ℕ))^2 ≤
      (((Finset.range M).filter fun i => ∃ p ∈ P, p ∣ i+1).card : ℝ) *
      (∑ p ∈ P, (w p ^ 2 * ↑(M/p : ℕ) + 2 *
        ∑ r ∈ P.filter (fun r => p < r), w p * w r * ↑(M/(p*r) : ℕ))) := by
  let W := (Finset.range M).filter fun i => ∃ p ∈ P, p ∣ i+1
  let x := fun p i : ℕ => if p ∣ i+1 then w p else 0
  let g := fun i : ℕ => ∑ p ∈ P, x p i
  have expand (T : Finset ℕ) (v : ℕ → ℝ) :
      (∑ p ∈ T, v p)^2 =
        ∑ p ∈ T, (v p^2 + 2 * ∑ r ∈ T.filter (fun r => p < r), v p * v r) := by
    induction T using Finset.induction_on_min with
    | empty => simp
    | insert p T first ih =>
      have hn : p ∉ T := fun hp => (first p hp).false
      have front : (insert p T).filter (fun r => p < r) = T := by
        rw [Finset.filter_insert,if_neg (lt_irrefl p)]
        exact Finset.filter_eq_self.mpr first
      rw [Finset.sum_insert hn,Finset.sum_insert hn,front,← Finset.mul_sum,add_sq,ih,
        mul_assoc 2 (v p)]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.filter_insert,if_neg (not_lt.mpr (first q hq).le)]
  have count (p : ℕ) (a : ℝ) :
      (∑ i ∈ Finset.range M, if p ∣ i+1 then a else 0) = a * ↑(M/p : ℕ) := by
    rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm]
  have pair (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P.filter (fun r => p < r)) :
      (∑ i ∈ Finset.range M, x p i * x r i) = w p * w r * ↑(M/(p*r) : ℕ) := by
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hr
    have cop := (Nat.coprime_primes (pr p hp) (pr r mem)).mpr lt.ne
    rw [← count (p*r) (w p * w r)]
    apply Finset.sum_congr rfl
    intro i _
    have both : p*r ∣ i+1 ↔ p ∣ i+1 ∧ r ∣ i+1 :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases a : p ∣ i+1 <;> by_cases b : r ∣ i+1 <;> simp [x,both,a,b]
  have diagonal (p : ℕ) :
      (∑ i ∈ Finset.range M, (x p i)^2) = w p^2 * ↑(M/p : ℕ) := by
    rw [← count p (w p^2)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p ∣ i+1 <;> simp [x,h]
  have sub : W ⊆ Finset.range M := Finset.filter_subset _ _
  have outside (i : ℕ) (hi : i ∈ Finset.range M) (h : i ∉ W) : g i = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact if_neg (fun dv => h (Finset.mem_filter.mpr ⟨hi,p,hp,dv⟩))
  have total : (∑ i ∈ W, g i) = ∑ p ∈ P, w p * ↑(M/p : ℕ) := by
    rw [Finset.sum_subset sub outside]
    unfold g
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => count p (w p)
  have sqtotal : (∑ i ∈ W, (g i)^2) =
      ∑ p ∈ P, (w p ^ 2 * ↑(M/p : ℕ) + 2 *
        ∑ r ∈ P.filter (fun r => p < r), w p * w r * ↑(M/(p*r) : ℕ)) := by
    have off (i : ℕ) (hi : i ∈ Finset.range M) (h : i ∉ W) : (g i)^2 = 0 := by
      simp [outside i hi h]
    have row (i : ℕ) : (g i)^2 = ∑ p ∈ P, ((x p i)^2 + 2 *
        ∑ r ∈ P.filter (fun r => p < r), x p i * x r i) :=
      expand P (fun p => x p i)
    rw [Finset.sum_subset sub off]
    simp_rw [row]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_add_distrib,diagonal,← Finset.mul_sum,Finset.sum_comm]
    exact congrArg (fun y : ℝ => w p ^ 2 * ↑(M/p : ℕ) + 2*y)
      (Finset.sum_congr rfl (pair p hp))
  rw [← total,← sqtotal]
  exact sq_sum_le_card_mul_sum_sq (s := W) (f := g)
