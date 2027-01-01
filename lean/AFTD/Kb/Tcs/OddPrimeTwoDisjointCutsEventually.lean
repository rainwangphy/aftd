import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDiscountGroupsEventually
import AFTD.Kb.Tcs.OddPrimeSmallGroupSwitch
import AFTD.Kb.Tcs.OddPrimePowerWithOverlap
import AFTD.Kb.Tcs.OddPrimePairByPermutation

/-!
# odd_prime_two_disjoint_cuts_eventually

Topic: graphs   Node: 18978be9df67

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Next union test for the square-root prefix in the divisibility construction.

For every sufficiently large natural n, let S be the set of odd primes r with r² < 2n. There is a map a from naturals to naturals sending S to primes p with 2p² ≤ n. For any disjoint subsets P,Q of the image of S, let u and v be the products of P and Q respectively. Count i in Fin n for which the images of the divisors of 2i+1 lying in S include all of P or all of Q. This count plus floor(n/(uv)) is at most floor(n/u)+floor(n/v).
-/

theorem odd_prime_two_disjoint_cuts_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      ∃ a : ℕ → ℕ, (∀ r ∈ S, (a r).Prime ∧ 2*(a r)*(a r) ≤ n) ∧
        ∀ P Q : Finset ℕ, P ⊆ S.image a → Q ⊆ S.image a → Disjoint P Q →
          (Finset.univ.filter fun i : Fin n =>
            (∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) ∨
            (∀ q ∈ Q, ∃ r ∈ S, a r = q ∧ r ∣ 2*i.val+1)).card +
          n / ((∏ p ∈ P, p) * ∏ q ∈ Q, q) ≤
          n / (∏ p ∈ P, p) + n / ∏ q ∈ Q, q := by
  obtain ⟨H,K,hH,N,hN⟩ := odd_prime_discount_groups_eventually
  obtain ⟨M,hM⟩ := odd_prime_small_group_switch H K hH
  refine ⟨max 32 (max M N),?_⟩
  intro n hn S
  obtain ⟨a,ha,cap,rcap,short⟩ := hN n (by omega)
  refine ⟨a,fun r hr => ⟨(ha _ hr).1,(ha _ hr).2.1⟩,?_⟩
  have pr (p : ℕ) (hp : p ∈ S.image a) : p.Prime := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact (ha _ hr).1
  let U (P : Finset ℕ) := ∏ p ∈ P, p
  have le (P : Finset ℕ) (hP : P ⊆ S.image a) (p : ℕ) (hp : p ∈ P) : p ≤ U P :=
    Nat.le_of_dvd (Finset.prod_pos fun q hq => (pr q (hP hq)).pos)
      (Finset.dvd_prod_of_mem (fun q => q) hp)
  intro P Q hP hQ dis
  rcases P.eq_empty_or_nonempty with rfl|neP
  · simp
  rcases Q.eq_empty_or_nonempty with rfl|neQ
  · simp [add_comm]
  by_cases large : H ≤ max (U P) (U Q)
  · have cuts := odd_prime_power_with_overlap (show 32 ≤ n by omega) hH S a
      (fun r hr => ⟨(Finset.mem_filter.mp hr).2.1,(ha r hr).1⟩) cap
    obtain ⟨pc,pd⟩ := cuts P hP
    obtain ⟨qc,qd⟩ := cuts Q hQ
    rw [Finset.filter_or]
    refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
    rcases le_total (U P) (U Q) with h|h
    · obtain ⟨p,hp⟩ := neP
      rw [max_eq_right h] at large
      rw [add_right_comm]
      exact Nat.add_le_add (pd (U Q) large ⟨p,hp,(le _ hP _ hp).trans h⟩) qc
    obtain ⟨q,hq⟩ := neQ
    rw [max_eq_left h] at large
    rw [add_assoc,mul_comm (∏ p ∈ P, p)]
    exact Nat.add_le_add pc (qd (U P) large ⟨q,hq,(le _ hQ _ hq).trans h⟩)
  have lo (p : ℕ) (hp : p ∈ P ∪ Q) : p < H := by
    rcases Finset.mem_union.mp hp with h|h
    · exact (le P hP p h).trans_lt (by omega)
    exact (le Q hQ p h).trans_lt (by omega)
  let T := S.filter (fun r => a r < H)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have apt (r : ℕ) (hr : r ∈ T) :=
    show r.Prime ∧ 2 < r ∧ (a r).Prime ∧ a r < r ∧ a r < H ∧ r ≤ K from by
      obtain ⟨hs,lt⟩ := Finset.mem_filter.mp hr
      obtain ⟨_,rp,odd,_⟩ := Finset.mem_filter.mp hs
      exact ⟨rp,odd,(ha _ hs).1,(ha _ hs).2.2,lt,short _ hs lt⟩
  have tcap (p : ℕ) (hp : p ∈ T.image a) :
      (∑ r ∈ T.filter (fun r => a r = p), 1/(r:ℝ)) ≤ (1-1/(H:ℝ))/p := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    have b := rcap _ (Finset.mem_image_of_mem a (sub hr))
    dsimp only at b
    rw [max_eq_left (by exact_mod_cast (Finset.mem_filter.mp hr).2.le : (a r:ℝ) ≤ H)] at b
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ sub) (fun _ _ _ => by positivity)) b
  obtain ⟨e,he⟩ := hM n (by omega) T a apt tcap
  rw [← Finset.prod_union dis]
  apply odd_prime_pair_by_permutation S a P Q
    (fun p hp => pr p (Finset.union_subset hP hQ hp)) e
  intro i r hr hp
  exact he i r (Finset.mem_filter.mpr ⟨hr,lo _ hp⟩)
