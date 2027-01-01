import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSharedSmallPair
import AFTD.Kb.Tcs.OddPrimePowerWithOverlap
import AFTD.Kb.Tcs.OddPrimePairByPermutation

/-!
# odd_prime_sorted_pair

Topic: graphs   Node: 4a6b2cf8818d

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Fix H ≥ 2 and J ≥ 0. For every sufficiently large n, let a map a finite set S of odd primes to primes. In each group p require reciprocal sum strictly below 1/p and sum of r^(log(2)/log(2n)−1) at most (1−1/max(H,p))/p. Suppose the groups with target below H can be transferred by a permutation at every order m ≥ J. For disjoint target sets C,P,Q with products c,u,v and u ≤ v, the number of odd labels below 2n meeting all demands in C ∪ P or in C ∪ Q is at most floor(n/(cu))+floor(n/(cv))−floor(n/(cuv)).
-/

theorem odd_prime_sorted_pair (H J : ℕ) (hH : 2 ≤ H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime) →
      (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) < 1/(p:ℝ)) →
      (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p),
        (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ (1-1/max (H:ℝ) (p:ℝ))/p) →
      (∀ m : ℕ, J ≤ m → ∃ e : Equiv.Perm (Fin m),
        ∀ i, ∀ r ∈ S, a r < H → r ∣ 2*i.val+1 → a r ∣ (e i).val+1) →
      ∀ C P Q : Finset ℕ, C ⊆ S.image a → P ⊆ S.image a → Q ⊆ S.image a →
      Disjoint C P → Disjoint C Q → Disjoint P Q → (∏ p ∈ P,p) ≤ ∏ q ∈ Q,q →
      (Finset.univ.filter fun i : Fin n =>
        (∀ p ∈ C ∪ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) ∨
        (∀ q ∈ C ∪ Q, ∃ r ∈ S, a r = q ∧ r ∣ 2*i.val+1)).card +
        n/(∏ p ∈ (C ∪ P) ∪ (C ∪ Q),p) ≤ n/(∏ p ∈ C ∪ P,p)+n/∏ q ∈ C ∪ Q,q := by
  obtain ⟨N,hN⟩ := odd_prime_shared_small_pair H J hH
  refine ⟨max 32 (max J N),?_⟩
  intro n hn S a pr cap pow sw C P Q hC hP hQ cp cq pq order
  have prime (p : ℕ) (h : p ∈ S.image a) : p.Prime := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact (pr _ hr).2.2
  let U (T : Finset ℕ) := ∏ p ∈ T,p
  have le (T : Finset ℕ) (hT : T ⊆ S.image a) (p : ℕ) (hp : p ∈ T) : p ≤ U T :=
    Nat.le_of_dvd (Finset.prod_pos fun q hq => (prime q (hT hq)).pos)
      (Finset.dvd_prod_of_mem (fun q => q) hp)
  have cuts := odd_prime_power_with_overlap (show 32 ≤ n by omega) hH S a
    (fun r h => ⟨(pr _ h).1,(pr _ h).2.2⟩) pow
  have un : (C ∪ P) ∪ (C ∪ Q) = (C ∪ P) ∪ Q := by ext; simp; tauto
  have dj : Disjoint (C ∪ P) Q := Finset.disjoint_union_left.mpr ⟨cq,pq⟩
  rw [un,Finset.prod_union dj]
  rcases P.eq_empty_or_nonempty with rfl|ne
  · simp only [Finset.union_empty,Finset.prod_union cq]
    let A (T : Finset ℕ) := Finset.univ.filter fun i : Fin n =>
      ∀ p ∈ T, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1
    apply Nat.add_le_add_right
    refine le_trans (Finset.card_le_card ?_) (cuts C hC).1
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact ((Finset.mem_filter.mp hi).2).elim id (fun h p hp => h _ (Finset.mem_union_left _ hp))
  obtain ⟨p,hp⟩ := ne
  have hu : 2 ≤ U P := (prime _ (hP hp)).two_le.trans (le P hP p hp)
  change U P ≤ U Q at order
  have hv : U P < U Q := by
    have cop : Nat.Coprime (U P) (U Q) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro r hr
      apply Nat.coprime_prod_right_iff.mpr
      intro t ht
      exact (Nat.coprime_primes (prime _ (hP hr)) (prime _ (hQ ht))).mpr
        (by rintro rfl; exact Finset.disjoint_left.mp pq hr ht)
    exact lt_of_le_of_ne order (fun eq => by
      have z := cop.eq_one_of_dvd (show U P ∣ U Q from dvd_of_eq eq)
      omega)
  have sum (cost : U Q ≥ H ∨ n/(U (C ∪ P)*U Q) = 0) :
      (Finset.univ.filter fun i : Fin n =>
        (∀ p ∈ C ∪ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) ∨
        (∀ q ∈ C ∪ Q, ∃ r ∈ S, a r = q ∧ r ∣ 2*i.val+1)).card +
        n/(U (C ∪ P)*U Q) ≤ n/U (C ∪ P)+n/U (C ∪ Q) := by
    obtain ⟨pc,pd⟩ := cuts (C ∪ P) (Finset.union_subset hC hP)
    have qc := (cuts (C ∪ Q) (Finset.union_subset hC hQ)).1
    rw [Finset.filter_or]
    refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
    rw [add_right_comm]
    apply Nat.add_le_add _ qc
    rcases cost with large|z
    · exact pd (U Q) large ⟨p,Finset.mem_union_right _ hp,(le P hP _ hp).trans order⟩
    rwa [z,add_zero]
  by_cases h : H ≤ U Q
  · exact sum (.inl h)
  by_cases big : U (C ∪ P)*U Q ≤ n
  swap
  · exact sum (.inr (Nat.div_eq_of_lt (lt_of_not_ge big)))
  have perm (m : ℕ) (hm : J ≤ m) : ∃ e : Equiv.Perm (Fin m),
      ∀ i, ∀ r ∈ S, a r ∈ P ∪ Q → r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
    obtain ⟨e,he⟩ := sw m hm
    refine ⟨e,?_⟩
    intro i r hr hm
    apply he i r hr
    rcases Finset.mem_union.mp hm with h1|h1
    · exact ((le P hP _ h1).trans order).trans_lt (lt_of_not_ge h)
    exact (le Q hQ _ h1).trans_lt (lt_of_not_ge h)
  rcases C.eq_empty_or_nonempty with rfl|nc
  · obtain ⟨e,he⟩ := perm n (by omega)
    simpa only [Finset.empty_union,Finset.prod_union pq] using
      odd_prime_pair_by_permutation S a P Q
        (fun p hp => prime p (Finset.union_subset hP hQ hp)) e he
  rw [Finset.prod_union cp,Finset.prod_union cq]
  apply hN n (by omega) S a pr cap _ C P Q hC hP hQ nc cp cq pq perm hu hv (lt_of_not_ge h)
  · simpa only [U,Finset.prod_union cp] using big
  intro p hp
  exact (pow p hp).trans (div_le_div_of_nonneg_right
    (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))
