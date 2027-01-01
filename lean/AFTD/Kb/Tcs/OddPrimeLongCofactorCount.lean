import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimePairByPermutation

/-!
# odd_prime_long_cofactor_count

Topic: graphs   Node: 8250625db54f

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let S,P,Q be finite sets of naturals with P,Q disjoint sets of primes and products u,v. Let a map naturals to naturals. Suppose a permutation e of Fin m sends all demands from P ∪ Q on 2i+1 to divisors of e(i)+1. If each odd integer y in a finite set Y below 2m has a source divisor in S mapping to each target in P or to each target in Q, then |Y|+floor(m/(uv)) ≤ floor(m/u)+floor(m/v).
-/

theorem odd_prime_long_cofactor_count {m : ℕ} (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, Odd y ∧ y < 2*m)
    (S : Finset ℕ) (a : ℕ → ℕ) (P Q : Finset ℕ) (pr : ∀ p ∈ P ∪ Q, p.Prime)
    (dis : Disjoint P Q)
    (sat : ∀ y ∈ Y, (∀ p ∈ P, ∃ r ∈ S, a r=p ∧ r ∣ y) ∨
      (∀ p ∈ Q, ∃ r ∈ S, a r=p ∧ r ∣ y))
    (e : Equiv.Perm (Fin m))
    (transfer : ∀ i, ∀ r ∈ S, a r ∈ P ∪ Q → r ∣ 2*i.val+1 → a r ∣ (e i).val+1) :
    Y.card + m / ((∏ p ∈ P,p) * ∏ p ∈ Q,p) ≤ m/(∏ p ∈ P,p) + m/∏ p ∈ Q,p := by
  have h := odd_prime_pair_by_permutation S a P Q pr e transfer
  rw [Finset.prod_union dis] at h
  refine le_trans (Nat.add_le_add_right ?_ _) h
  rcases Y.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨y₀,hy₀⟩ := ne
  have mpos := (hy y₀ hy₀).2
  let f : ℕ → Fin m := fun y => if h : y/2 < m then ⟨y/2,h⟩ else e.symm ⟨0,by omega⟩
  have eq (y : ℕ) (h : y ∈ Y) : 2*(f y).val+1 = y := by
    obtain ⟨oy,lt⟩ := hy _ h
    have := Nat.odd_iff.mp oy
    simp only [f,dif_pos (show y/2 < m by omega)]
    omega
  apply Finset.card_le_card_of_injOn f
  · intro y h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [eq _ h]
    exact sat y h
  intro y h z h' same
  exact (eq y h).symm.trans ((congrArg (fun i : Fin m => 2*i.val+1) same).trans (eq z h'))
