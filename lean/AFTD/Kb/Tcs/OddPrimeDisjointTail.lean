import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDisjointReciprocalsFrom

/-!
# odd_prime_disjoint_tail

Topic: graphs   Node: 2c3910440688

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let H ≥ 2 and p ≥ 0 be integers. In a finite family of pairwise disjoint sets of primes above p, assume each set has at least two members and product at least 8H². The sum of the reciprocals of all those products is at most 1/max(H,p).
-/

theorem odd_prime_disjoint_tail (Γ : Finset (Finset ℕ))
    (valid : ∀ Q ∈ Γ, 2 ≤ Q.card ∧ ∀ q ∈ Q, q.Prime)
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q)
    (H p : ℕ) (hH : 2 ≤ H)
    (large : ∀ Q ∈ Γ, 8*H*H ≤ ∏ q ∈ Q, q)
    (low : ∀ Q ∈ Γ, ∀ q ∈ Q, p < q) :
    (∑ Q ∈ Γ, 1/((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ 1/max (H:ℝ) (p:ℝ) := by
  classical
  by_cases hp : H ≤ p
  · rw [max_eq_right (show (H:ℝ) ≤ p by exact_mod_cast hp)]
    exact odd_prime_disjoint_reciprocals_from Γ valid dis p (by omega)
      (fun Q hQ q hq => (low Q hQ q hq).le)
  rw [max_eq_left (show (p:ℝ) ≤ H by exact_mod_cast (lt_of_not_ge hp).le)]
  let test := fun Q : Finset ℕ => ∀ q ∈ Q, 2*H ≤ q
  let F := Γ.filter test
  let E := Γ.filter (fun Q => ¬test Q)
  let w := fun Q : Finset ℕ => 1/((∏ q ∈ Q, q : ℕ) : ℝ)
  have sf : F ⊆ Γ := Finset.filter_subset _ _
  have se : E ⊆ Γ := Finset.filter_subset _ _
  have far : (∑ Q ∈ F, w Q) ≤ 1/((2*H:ℕ):ℝ) :=
    odd_prime_disjoint_reciprocals_from F (fun Q hQ => valid Q (sf hQ))
      (fun P hP Q hQ => dis P (sf hP) Q (sf hQ)) (2*H) (by omega)
      (fun Q hQ => (Finset.mem_filter.mp hQ).2)
  have cnt : E.card ≤ 2*H := by
    let m (Q : Finset ℕ) :=
      if h : ∃ q ∈ Q, q < 2*H then Classical.choose h else 0
    have hm (Q : Finset ℕ) (hQ : Q ∈ E) : m Q ∈ Q ∧ m Q < 2*H := by
      have hex : ∃ q ∈ Q, q < 2*H := by
        by_contra! bad
        exact (Finset.mem_filter.mp hQ).2 bad
      unfold m
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    rw [← Finset.card_range (2*H)]
    apply Finset.card_le_card_of_injOn m
    · exact fun Q hQ => Finset.mem_range.mpr (hm Q hQ).2
    intro P hP Q hQ eq
    by_contra bad
    exact Finset.disjoint_left.mp (dis P (se hP) Q (se hQ) bad) (hm P hP).1
      (by rw [eq]; exact (hm Q hQ).1)
  have hpos : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have near : (∑ Q ∈ E, w Q) ≤ 2*(H:ℝ)*(1/(8*H*H)) := by
    calc
      _ ≤ ∑ _Q ∈ E, 1/(8*(H:ℝ)*H) := by
        apply Finset.sum_le_sum
        intro Q hQ
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large Q (se hQ))
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  change (∑ Q ∈ Γ, w Q) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Γ test w]
  refine (add_le_add far near).trans ?_
  push_cast
  field_simp
  <;> nlinarith
