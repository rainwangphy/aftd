import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeRowCover
import AFTD.Kb.Tcs.FiniteRepackMatchingIff
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.Tcs.OddPrimeOfAnchorPerm
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_of_row_capacities

Topic: graphs   Node: 78e1bdd53074

Provenance: original. Related work: OP-4714, arXiv:2612.45069 §1 and arXiv:2208.08488 Conjecture 25. A sufficient arithmetic condition for a universal prime-to-odd-prime labeling transfer.

Let A be a finite set of primes whose pairwise products including squares are at least 2n and let a be a map sending each prime s outside A with 3s < 2n to a prime. A finite set J of natural numbers indexing places has row primes p(j) and natural capacities c(j). At each natural threshold k there are at least as many places of capacity at least k as r in A with floor((2n−1)/r) at least k. Let S consist of i in Fin n for which 2i+1 is divisible by no member of A. For each upward closed family U of finite sets of naturals, allow a different packing as follows. For each place j and odd t ≤ c(j) give a positive multiplier z(j,t) whose prime factors are at most p(j), with p(j)z(j,t) ≤ n and with a(s) dividing z(j,t) for every prime s dividing t with 3s < 2n. Within each row prime the multipliers distinguish (j,t). Among the numbers from 1 through n left after excluding all p(j)z(j,t), at least as many have prime factor set in U as indices i in S with odd_label_anchors a i in U. If these packings exist, every simple graph on Fin n admitting coprime labels f(i)+1 on edges for a permutation f admits coprime labels 2g(i)+1 on edges for a permutation g.
-/

open Classical in
theorem odd_prime_of_row_capacities {n : ℕ} (A J : Finset ℕ)
    (prime : ∀ r ∈ A, r.Prime)
    (sep : ∀ r ∈ A, ∀ s ∈ A, 2*n ≤ r*s)
    (a p c : ℕ → ℕ)
    (ha : ∀ s : ℕ, s.Prime → 3*s < 2*n → s ∉ A → (a s).Prime)
    (hp : ∀ j ∈ J, (p j).Prime)
    (count : ∀ k : ℕ, (A.filter fun r => k ≤ (2*n-1)/r).card ≤
      (J.filter fun j => k ≤ c j).card)
    (S : Finset (Fin n))
    (hs : ∀ i, i ∈ S ↔ ¬∃ r ∈ A, r ∣ 2*i.val+1)
    (room : ∀ U : Finset ℕ → Prop, Monotone U → ∃ z : ℕ → ℕ → ℕ,
      (∀ j ∈ J, ∀ t, Odd t → t ≤ c j →
      0 < z j t ∧ p j * z j t ≤ n ∧
      (∀ q ∈ (z j t).primeFactors, q ≤ p j) ∧
      ∀ s : ℕ, s.Prime → 3*s < 2*n → s ∣ t → a s ∣ z j t) ∧
      (∀ j ∈ J, ∀ k ∈ J, p j = p k →
      ∀ t, Odd t → t ≤ c j → ∀ u, Odd u → u ≤ c k → z j t = z k u → j = k ∧ t = u) ∧
      (S.filter fun i => U (odd_label_anchors a i)).card ≤
      (Finset.univ.filter fun y : Fin n => U (y.val+1).primeFactors ∧
        ¬∃ j ∈ J, ∃ t, Odd t ∧ t ≤ c j ∧ y.val+1 = p j*z j t).card)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  classical
  obtain ⟨b,out,ins,build⟩ := odd_prime_row_cover A J prime sep a p c ha hp count
  have hb (r : ℕ) (hr : r.Prime) (hh : 3*r < 2*n) : (b r).Prime := by
    by_cases hu : r ∈ A
    · obtain ⟨j,hj,heq⟩ := ins r hu
      rw [heq]
      exact hp _ hj
    rw [out _ hu]
    exact ha _ hr hh hu
  have same (i : Fin n) (hi : i ∈ S) : odd_label_anchors b i = odd_label_anchors a i := by
    apply Finset.image_congr
    intro r hr
    exact out _ (fun h => (hs i).mp hi
      ⟨r,h,Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1⟩)
  suffices hmatch : ∃ e : Equiv.Perm (Fin n), ∀ i,
      odd_label_anchors b i ≤ ((e i).val+1).primeFactors by
    obtain ⟨g,hg⟩ := hmatch
    exact odd_prime_of_anchor_perm b hb g hg G h
  apply (finite_repack_matching_iff (odd_label_anchors b) (fun y : Fin n => (y.val+1).primeFactors) S).mpr
  intro U hu
  obtain ⟨z,pack,disj,hc⟩ := room U hu
  obtain ⟨e,he⟩ := build z pack disj
  have side (i : Fin n) (hi : i ∉ S) : ∃ r ∈ A, r ∣ 2*i.val+1 := by
    by_contra hn
    exact hi ((hs i).mpr hn)
  refine ⟨e,fun i hi => (he i (side i hi)).1, ?_⟩
  refine le_trans (Finset.card_le_card ?_) (hc.trans ?_)
  · intro i hi
    obtain ⟨his,hU⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨his,by rwa [← same i his]⟩
  apply Finset.card_le_card_of_injOn e.symm _ e.symm.injective.injOn
  intro y hy
  obtain ⟨_,hyu,hn⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨?_,by simpa only [Equiv.apply_symm_apply] using hyu⟩
  by_contra hno
  apply hn
  simpa only [Equiv.apply_symm_apply] using (he _ (side _ hno)).2
