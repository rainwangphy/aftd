import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteThresholdEmbedding
import AFTD.Kb.Tcs.PrimeRowUniqueMultiplier
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.Tcs.FiniteMatchingForceSlots

/-!
# odd_prime_row_cover

Topic: graphs   Node: 5e1d3c3b468b

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Let A and J be finite sets of naturals with A consisting of primes whose pairwise products, including squares, are at least 2n. Take functions a,p,c to the natural numbers. Assume a(s) prime for primes s outside A with 3s < 2n. Each place j in J has prime p(j) and capacity c(j). At every threshold k at least as many places have capacity at least k as primes r in A with floor((2n−1)/r) at least k. Then some b agrees with a outside A and maps A to the row primes with the following uniform property. Let z be any family of multipliers satisfying these conditions. For odd t up to the capacity of j, the positive multiplier z(j,t) satisfies p(j) z(j,t) ≤ n, has all prime factors ≤ p(j) and is divisible by a(s) for every prime s dividing t with 3s < 2n. Within each p, these multipliers distinguish (j,t). For every such choice of multipliers there is a permutation e of Fin n with both of the following properties for every i with 2i+1 divisible by a member of A. The set odd_label_anchors b i is contained in the set of prime factors of e(i)+1. Also e(i)+1 equals p(j)z(j,t) for some j in J and odd t ≤ c(j).
-/

theorem odd_prime_row_cover {n : ℕ} (A J : Finset ℕ)
    (prime : ∀ r ∈ A, r.Prime)
    (sep : ∀ r ∈ A, ∀ s ∈ A, 2*n ≤ r*s)
    (a p c : ℕ → ℕ)
    (ha : ∀ s : ℕ, s.Prime → 3*s < 2*n → s ∉ A → (a s).Prime)
    (hp : ∀ j ∈ J, (p j).Prime)
    (count : ∀ k : ℕ, (A.filter fun r => k ≤ (2*n-1)/r).card ≤
      (J.filter fun j => k ≤ c j).card) :
    ∃ b : ℕ → ℕ, (∀ r ∉ A, b r = a r) ∧ (∀ r ∈ A, ∃ j ∈ J, b r = p j) ∧
      ∀ z : ℕ → ℕ → ℕ,
      (∀ j ∈ J, ∀ t, Odd t → t ≤ c j →
      0 < z j t ∧ p j * z j t ≤ n ∧
      (∀ q ∈ (z j t).primeFactors, q ≤ p j) ∧
      ∀ s : ℕ, s.Prime → 3*s < 2*n → s ∣ t → a s ∣ z j t) →
      (∀ j ∈ J, ∀ k ∈ J, p j = p k →
      ∀ t, Odd t → t ≤ c j → ∀ u, Odd u → u ≤ c k → z j t = z k u → j = k ∧ t = u) →
      ∃ e : Equiv.Perm (Fin n), ∀ i, (∃ r ∈ A, r ∣ 2*i.val+1) →
        odd_label_anchors b i ⊆ ((e i).val+1).primeFactors ∧
        ∃ j ∈ J, ∃ t, Odd t ∧ t ≤ c j ∧ (e i).val+1 = p j*z j t := by
  classical
  obtain ⟨f, hf, hc⟩ := finite_threshold_embedding A J (fun r => (2*n-1)/r) c count
  let b (r : ℕ) := if h : r ∈ A then p (f ⟨r,h⟩) else a r
  have out (r : ℕ) (hr : r ∉ A) : b r = a r := dif_neg hr
  have ins (r : A) : b r.val = p (f r) := dif_pos r.property
  refine ⟨b, out, fun r hr => ⟨f ⟨r,hr⟩,(hc _).1,ins ⟨r,hr⟩⟩, ?_⟩
  intro z pack disj
  let F (i y : Fin n) := ∃ (r : A) (t : ℕ), Odd t ∧ t ≤ c (f r) ∧
    2*i.val+1 = r.val*t ∧ y.val+1 = p (f r)*z (f r) t
  have one : ∀ i j y, F i y → F j y → i = j := by
    intro i j y hi hj
    obtain ⟨r,t,ht,htc,hir,hy⟩ := hi
    obtain ⟨s,u,hu,huc,hjs,hy'⟩ := hj
    have hr := (hc r).1
    have hs := (hc s).1
    obtain ⟨htz,_,hst,_⟩ := pack _ hr t ht htc
    obtain ⟨huz,_,hsu,_⟩ := pack _ hs u hu huc
    obtain ⟨he, hz⟩ := prime_row_unique_multiplier (hp _ hr) (hp _ hs)
      htz huz hst hsu (hy.symm.trans hy')
    obtain ⟨he',rfl⟩ := disj _ hr _ hs he t ht htc u hu huc hz
    have heq := hf he'
    subst s
    omega
  obtain ⟨e,-,he⟩ := finite_matching_force_slots (fun _ _ => True) F one
    (by intros; exact ⟨trivial,trivial⟩) ⟨Equiv.refl _, by simp⟩
  refine ⟨e, ?_⟩
  intro i h
  have possible : ∃ y, F i y := by
    obtain ⟨r,hr,t,hit⟩ := h
    let u : A := ⟨r, hr⟩
    have ht : Odd t := (Nat.odd_mul.mp (show Odd (r*t) from ⟨i.val,hit.symm⟩)).2
    have htc : t ≤ c (f u) := by
      refine le_trans ?_ (hc u).2
      apply (Nat.le_div_iff_mul_le (prime _ hr).pos).mpr
      rw [Nat.mul_comm t r]
      omega
    obtain ⟨hz,hz',_⟩ := pack _ (hc u).1 t ht htc
    have hpos := Nat.mul_pos (hp _ (hc u).1).pos hz
    exact ⟨⟨p (f u)*z (f u) t-1, by omega⟩,u,t,ht,htc,hit,Nat.sub_add_cancel hpos⟩
  obtain ⟨r,t,ht,htc,hir,hy⟩ := he i possible
  refine ⟨?_, f r,(hc r).1,t,ht,htc,hy⟩
  intro q hq
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hs,hs'⟩ := Finset.mem_filter.mp hs
  have hsp := Nat.prime_of_mem_primeFactors hs
  have hd := Nat.dvd_of_mem_primeFactors hs
  rw [hir] at hd
  rcases hsp.dvd_mul.mp hd with h | h
  · have heq := (Nat.prime_dvd_prime_iff_eq hsp (prime _ r.property)).mp h
    rw [heq, ins, hy]
    exact (hp _ (hc r).1).mem_primeFactors (dvd_mul_right _ _) (by omega)
  have hsA : s ∉ A := by
    intro hsA
    have htpos : 0 < t := by
      obtain ⟨m,hm⟩ := ht
      omega
    have hle := Nat.mul_le_mul_left r.val (Nat.le_of_dvd htpos h)
    have hsep := sep _ r.property s hsA
    omega
  rw [out _ hsA]
  have hdiv := (pack _ (hc r).1 t ht htc).2.2.2 s hsp hs' h
  exact (ha s hsp hs' hsA).mem_primeFactors
    (by rw [hy]; exact dvd_mul_of_dvd_right hdiv _) (Nat.succ_ne_zero _)
