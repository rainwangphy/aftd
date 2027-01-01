import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteThresholdOverflow
import AFTD.Kb.Tcs.OddPrimeOverflowCount
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.Tcs.OddPrimeRowCover
import AFTD.Kb.Tcs.FiniteRepackMatchingIff
import AFTD.Kb.Tcs.OddPrimeOfAnchorPerm
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_of_row_overflow

Topic: graphs   Node: a79c3a10b4bf

Provenance: original. Related work: OP-4714, arXiv:2612.45069 §1 and arXiv:2208.08488 Conjecture 25. A transfer using a common anchor to absorb shortages in the large-prime rows.

Take a finite set A of primes whose pairwise products, including squares, are at least 2n. Let a be a map of naturals taking a common value q on A and sending all primes s with 3s < 2n to primes. Each place j in a finite set J of naturals has a prime p(j) and natural capacity c(j). Let δ be a nonincreasing function on naturals with natural values. For every natural k at most δ(k) more elements r in A have floor((2n−1)/r) ≥ k than there are places of capacity at least k. Let S consist of i in Fin n where no member of A divides 2i+1. For every upward closed family U of finite sets of naturals that excludes the empty set, assume a packing depending on U exists. For every j in J and odd t ≤ c(j) it gives a positive z(j,t) with p(j)z(j,t) ≤ n, all prime factors of z(j,t) at most p(j), and a(s) dividing z(j,t) whenever s is prime, 3s < 2n and s divides t. Within each row prime p(j), the multipliers distinguish (j,t). Among integers 1 through n left after excluding all these p(j)z(j,t), the count with prime factor set in U must be at least the following sum. Count i in S with odd_label_anchors a i in U and add δ(t) for each odd t below 2n for which U contains the union of {q} and the image under a of the prime divisor set of t. Then any simple graph on Fin n admitting coprime labels f(i)+1 on all edges from a permutation f admits coprime labels 2g(i)+1 on all edges from a permutation g.
-/

open Classical in
theorem odd_prime_of_row_overflow {n : ℕ} (A J : Finset ℕ)
    (prime : ∀ r ∈ A, r.Prime)
    (sep : ∀ r ∈ A, ∀ s ∈ A, 2*n ≤ r*s)
    (a p c δ : ℕ → ℕ) (q : ℕ)
    (ha : ∀ s : ℕ, s.Prime → 3*s < 2*n → (a s).Prime)
    (base : ∀ r ∈ A, a r = q) (ant : Antitone δ)
    (hp : ∀ j ∈ J, (p j).Prime)
    (count : ∀ k : ℕ, (A.filter fun r => k ≤ (2*n-1)/r).card ≤
      (J.filter fun j => k ≤ c j).card + δ k)
    (S : Finset (Fin n))
    (hs : ∀ i, i ∈ S ↔ ¬∃ r ∈ A, r ∣ 2*i.val+1)
    (room : ∀ U : Finset ℕ → Prop, Monotone U → ¬U ∅ → ∃ z : ℕ → ℕ → ℕ,
      (∀ j ∈ J, ∀ t, Odd t → t ≤ c j →
      0 < z j t ∧ p j * z j t ≤ n ∧
      (∀ q ∈ (z j t).primeFactors, q ≤ p j) ∧
      ∀ s : ℕ, s.Prime → 3*s < 2*n → s ∣ t → a s ∣ z j t) ∧
      (∀ j ∈ J, ∀ k ∈ J, p j = p k →
      ∀ t, Odd t → t ≤ c j → ∀ u, Odd u → u ≤ c k → z j t = z k u → j = k ∧ t = u) ∧
      (S.filter fun i => U (odd_label_anchors a i)).card +
      (∑ t ∈ (Finset.range (2*n)).filter (fun t => Odd t ∧ U (insert q (t.primeFactors.image a))), δ t) ≤
      (Finset.univ.filter fun y : Fin n => U (y.val+1).primeFactors ∧
        ¬∃ j ∈ J, ∃ t, Odd t ∧ t ≤ c j ∧ y.val+1 = p j*z j t).card)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  classical
  obtain ⟨P,sub,hc,hδ⟩ := finite_threshold_overflow A J (fun r => (2*n-1)/r) c δ ant count
  let S' := Finset.univ.filter fun i : Fin n => ¬∃ r ∈ P, r ∣ 2*i.val+1
  have hs' (i : Fin n) : i ∈ S' ↔ ¬∃ r ∈ P, r ∣ 2*i.val+1 := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨b,out,ins,build⟩ := odd_prime_row_cover P J (fun r hr => prime _ (sub hr))
    (fun r hr s hss => sep _ (sub hr) _ (sub hss)) a p c (fun s h h' _ => ha s h h') hp hc
  have hb (r : ℕ) (hr : r.Prime) (hh : 3*r < 2*n) : (b r).Prime := by
    by_cases hu : r ∈ P
    · obtain ⟨j,hj,heq⟩ := ins r hu
      rw [heq]
      exact hp _ hj
    rw [out _ hu]
    exact ha _ hr hh
  have same (i : Fin n) (hi : i ∈ S') : odd_label_anchors b i = odd_label_anchors a i := by
    apply Finset.image_congr
    intro r hr
    exact out _ (fun h => (hs' i).mp hi
      ⟨r,h,Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1⟩)
  suffices hmatch : ∃ e : Equiv.Perm (Fin n), ∀ i,
      odd_label_anchors b i ≤ ((e i).val+1).primeFactors by
    obtain ⟨g,hg⟩ := hmatch
    exact odd_prime_of_anchor_perm b hb g hg G h
  apply (finite_repack_matching_iff (odd_label_anchors b) (fun y : Fin n => (y.val+1).primeFactors) S').mpr
  intro U hu
  have side (i : Fin n) (hi : i ∉ S') : ∃ r ∈ P, r ∣ 2*i.val+1 := by
    by_contra hn
    exact hi ((hs' i).mpr hn)
  by_cases hu0 : U ∅
  · obtain ⟨z,hz,hd,_⟩ := room (fun _ => False) (by intro _ _ _ h; exact h) (by simp)
    obtain ⟨e,he⟩ := build z hz hd
    refine ⟨e,fun i hi => (he i (side i hi)).1, Finset.card_le_card ?_⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hu (Finset.empty_subset _) hu0⟩
  obtain ⟨z,hz,hd,hr⟩ := room U hu hu0
  obtain ⟨e,he⟩ := build z hz hd
  refine ⟨e,fun i hi => (he i (side i hi)).1, ?_⟩
  let T := Finset.univ.filter fun i : Fin n =>
    (∃ r ∈ A \ P, r ∣ 2*i.val+1) ∧ U (odd_label_anchors a i)
  have hm : ∀ r ∈ A \ P, r.Prime ∧ a r = q := by
    intro r h
    have hA := (Finset.mem_sdiff.mp h).1
    exact ⟨prime _ hA,base _ hA⟩
  have ht := odd_prime_overflow_count a q (A \ P) hm δ hδ U hu
  have hsub : (S'.filter fun i => U (odd_label_anchors a i)) ⊆
      (S.filter fun i => U (odd_label_anchors a i)) ∪ T := by
    intro i hi
    obtain ⟨hi,hU⟩ := Finset.mem_filter.mp hi
    by_cases hS : i ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hU⟩)
    have hex : ∃ r ∈ A, r ∣ 2*i.val+1 := by
      by_contra hn
      exact hS ((hs i).mpr hn)
    obtain ⟨r,hA,hdv⟩ := hex
    have hn : r ∉ P := fun h => (hs' i).mp hi ⟨r,h,hdv⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨r,Finset.mem_sdiff.mpr ⟨hA,hn⟩,hdv⟩,hU⟩)
  have cost := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add_left ht _).trans hr))
  refine le_trans (Finset.card_le_card ?_) (cost.trans ?_)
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
