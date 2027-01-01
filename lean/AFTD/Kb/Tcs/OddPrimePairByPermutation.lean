import AFTD.Prelude

/-!
# odd_prime_pair_by_permutation

Topic: graphs   Node: e78a569d63cb

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let S,P,Q be finite sets of naturals, all members of P and Q prime, and let a be a map on naturals. Suppose a permutation e of Fin n sends i with r in S dividing 2i+1 and a(r) in P or Q to e(i) with a(r) dividing e(i)+1. The number of indices whose images under a of divisors in S contain P or contain Q, plus floor(n divided by the product over P ∪ Q), is at most the sum of the two floors using P and Q separately.
-/

theorem odd_prime_pair_by_permutation {n : ℕ} (S : Finset ℕ) (a : ℕ → ℕ)
    (P Q : Finset ℕ) (pr : ∀ p ∈ P ∪ Q, p.Prime) (e : Equiv.Perm (Fin n))
    (transfer : ∀ i, ∀ r ∈ S, a r ∈ P ∪ Q → r ∣ 2*i.val+1 → a r ∣ (e i).val+1) :
    (Finset.univ.filter fun i : Fin n =>
      (∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) ∨
      (∀ q ∈ Q, ∃ r ∈ S, a r = q ∧ r ∣ 2*i.val+1)).card +
    n / (∏ p ∈ P ∪ Q, p) ≤ n / (∏ p ∈ P, p) + n / ∏ q ∈ Q, q := by
  let M (T : Finset ℕ) := (Finset.range n).filter fun j => (∏ p ∈ T, p) ∣ j+1
  have count (T : Finset ℕ) : (M T).card = n / ∏ p ∈ T, p := Nat.card_multiples _ _
  have mem (T : Finset ℕ) (ht : T ⊆ P ∪ Q) (i : Fin n)
      (h : ∀ p ∈ T, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) : (e i).val ∈ M T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e i).isLt,?_⟩
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have sub : T ⊆ P ∪ Q := fun _ hx => ht (Finset.mem_insert_of_mem hx)
      have pm := ht (Finset.mem_insert_self p T)
      have cop : p.Coprime (∏ q ∈ T, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes (pr p pm) (pr q (sub hq))).mpr (by rintro rfl; contradiction)
      obtain ⟨r,hr,heq,dvd⟩ := h p (Finset.mem_insert_self p T)
      apply cop.mul_dvd_of_dvd_of_dvd _ (ih sub (fun q hq => h q (Finset.mem_insert_of_mem hq)))
      simpa only [heq] using transfer i r hr (by rwa [heq]) dvd
  have sub (T : Finset ℕ) (ht : T ⊆ P ∪ Q) : M (P ∪ Q) ⊆ M T := by
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨h1,dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id ht) h2⟩
  rw [← count P,← count Q,← count (P ∪ Q),← Finset.card_union_add_card_inter]
  apply Nat.add_le_add _ (Finset.card_le_card (Finset.subset_inter
    (sub P Finset.subset_union_left) (sub Q Finset.subset_union_right)))
  apply Finset.card_le_card_of_injOn (fun i : Fin n => (e i).val) _
    (fun _ _ _ _ h => e.injective (Fin.ext h))
  intro i hi
  apply Finset.mem_union.mpr
  exact ((Finset.mem_filter.mp hi).2).imp (mem P Finset.subset_union_left i)
    (mem Q Finset.subset_union_right i)
