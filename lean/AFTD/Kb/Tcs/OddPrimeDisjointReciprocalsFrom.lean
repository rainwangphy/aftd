import AFTD.Prelude

/-!
# odd_prime_disjoint_reciprocals_from

Topic: graphs   Node: 76b860f9679a

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

For a finite family of pairwise disjoint sets of primes with at least two primes per set and every prime at least a positive integer N, the sum of the reciprocals of the products is at most 1/N.
-/

theorem odd_prime_disjoint_reciprocals_from (Γ : Finset (Finset ℕ))
    (valid : ∀ Q ∈ Γ, 2 ≤ Q.card ∧ ∀ q ∈ Q, q.Prime)
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q)
    (N : ℕ) (hN : 0 < N) (low : ∀ Q ∈ Γ, ∀ q ∈ Q, N ≤ q) :
    (∑ Q ∈ Γ, 1/((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ 1/(N:ℝ) := by
  classical
  let f := fun q : ℕ => 1 / ((q:ℝ) * (q+1))
  have tel (U : Finset ℕ) (k : ℕ) (hk : 0 < k) (hl : ∀ q ∈ U, k ≤ q) :
      (∑ q ∈ U, f q) ≤ 1/(k:ℝ) := by
    induction U using Finset.induction_on_min generalizing k with
    | empty => rw [Finset.sum_empty]; positivity
    | insert r U hr ih =>
      have hn : r ∉ U := fun h => (hr _ h).false
      have hkr := hl r (Finset.mem_insert_self _ _)
      have rp : (0:ℝ) < r := by exact_mod_cast hk.trans_le hkr
      rw [Finset.sum_insert hn]
      calc
        _ ≤ f r + 1/((r+1:ℕ):ℝ) :=
          add_le_add le_rfl (ih (r+1) (Nat.succ_pos _) (fun q hq => hr q hq))
        _ = 1/(r:ℝ) := by
          unfold f
          push_cast
          field_simp
          <;> ring
        _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hkr)
  let m (Q : Finset ℕ) := if h : Q.Nonempty then Q.min' h else 0
  have least (Q : Finset ℕ) (hQ : Q ∈ Γ) : m Q ∈ Q ∧ ∀ q ∈ Q, m Q ≤ q := by
    have ne : Q.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (valid Q hQ).1)
    unfold m
    rw [dif_pos ne]
    exact ⟨Finset.min'_mem Q ne,fun q hq => Finset.min'_le Q q hq⟩
  have inj : Set.InjOn m (↑Γ : Set (Finset ℕ)) := by
    intro P hP Q hQ eq
    by_contra bad
    exact Finset.disjoint_left.mp (dis P hP Q hQ bad) (least P hP).1
      (by rw [eq]; exact (least Q hQ).1)
  have charge (Q : Finset ℕ) (hQ : Q ∈ Γ) :
      1/((∏ q ∈ Q, q : ℕ) : ℝ) ≤ f (m Q) := by
    obtain ⟨hc,pr⟩ := valid Q hQ
    obtain ⟨hm,le⟩ := least Q hQ
    obtain ⟨r,hr⟩ : (Q.erase (m Q)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hm]
      omega
    obtain ⟨hne,hrQ⟩ := Finset.mem_erase.mp hr
    have hmr : m Q + 1 ≤ r := Nat.succ_le_of_lt ((le r hrQ).lt_of_ne hne.symm)
    have hpos : 0 < ∏ q ∈ Q.erase (m Q), q :=
      Finset.prod_pos fun q hq => (pr q (Finset.mem_erase.mp hq).2).pos
    have hprod : m Q * (m Q + 1) ≤ ∏ q ∈ Q, q := by
      calc
        _ ≤ m Q * ∏ q ∈ Q.erase (m Q), q :=
          Nat.mul_le_mul_left _ (hmr.trans (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hr)))
        _ = _ := by rw [Nat.mul_comm]; exact Finset.prod_erase_mul Q id hm
    have mp : (0:ℝ) < m Q := by exact_mod_cast (pr _ hm).pos
    unfold f
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hprod)
  calc
    _ ≤ ∑ Q ∈ Γ, f (m Q) := Finset.sum_le_sum charge
    _ = ∑ q ∈ Γ.image m, f q := by rw [Finset.sum_image inj]
    _ ≤ _ := tel _ N hN (by
      intro q hq
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hq
      exact low Q hQ _ (least Q hQ).1)
