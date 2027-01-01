import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeOfAnchorPerm
import AFTD.Kb.Tcs.DivisorMatchingPrimeReserve
import AFTD.Kb.Tcs.PrimeSupportFiberBudget
import AFTD.Kb.Tcs.OddLabelAnchors

/-!
# odd_prime_of_independent_anchor_matchings

Topic: graphs   Node: 4ffadf9c6b03

Provenance: original. Related work: OP-4714, arXiv:2612.45069 §1 and arXiv:2208.08488 Conjecture 25. A conditional separation of the simultaneous divisibility demands into two independent matchings with a reserve of primes.

Fix natural numbers n,T,B,b,k,K satisfying T ≤ B, B > 0, k > 0 and k^(b*k) ≤ K. Fix a function a on naturals with a(r) prime for every prime r satisfying 3r < 2n. For a finite set S of indices in Fin n, suppose every prime in odd_label_anchors a i is at most T for i in S, and for each i outside S some prime in odd_label_anchors a i exceeds B. For every p ≤ T, at most b integers r in the range 0 ≤ r < 2n are prime and satisfy both 3r < 2n and a(r)=p. Fix a finite set R of primes in the interval (T,B] such that 2n K^K floor(n/B) ≤ |R|^k. Assume there exists a permutation e of Fin n with odd_label_anchors a i contained in the prime factor set of e(i)+1 whenever i is in S and B times the product of its distinct anchors exceeds n. Separately assume there exists a permutation e' of Fin n with odd_label_anchors a i contained in the prime factor set of e'(i)+1 for every i outside S, unconditionally. For any simple graph G on Fin n, if some permutation f gives coprime labels f(i)+1 and f(j)+1 on all edges ij, then some permutation g gives coprime labels 2g(i)+1 and 2g(j)+1 on all edges ij.
-/

theorem odd_prime_of_independent_anchor_matchings {n T B b k K : ℕ}
    (hTB : T ≤ B) (hB : 0 < B) (hk : 0 < k) (hK : k^(b*k) ≤ K)
    (a : ℕ → ℕ) (ha : ∀ r : ℕ, r.Prime → 3*r < 2*n → (a r).Prime)
    (S : Finset (Fin n))
    (small : ∀ i ∈ S, ∀ p ∈ odd_label_anchors a i, p ≤ T)
    (large : ∀ i ∉ S, ∃ p ∈ odd_label_anchors a i, B < p)
    (mult : ∀ p ≤ T, ((Finset.range (2*n)).filter fun r =>
      r.Prime ∧ 3*r < 2*n ∧ a r = p).card ≤ b)
    (R : Finset ℕ) (gap : ∀ q ∈ R, q.Prime ∧ T < q ∧ q ≤ B)
    (budget : 2*n * (K^K * (n/B)) ≤ R.card^k)
    (high : ∃ e : Equiv.Perm (Fin n), ∀ i ∈ S,
      n < B * (∏ p ∈ odd_label_anchors a i, p) →
      odd_label_anchors a i ⊆ ((e i).val+1).primeFactors)
    (tail : ∃ e : Equiv.Perm (Fin n), ∀ i ∉ S,
      odd_label_anchors a i ⊆ ((e i).val+1).primeFactors)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  classical
  let D (i : Fin n) := ∏ p ∈ odd_label_anchors a i, p
  have hpr (i : Fin n) : ∀ p ∈ odd_label_anchors a i, Nat.Prime p := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hf,hlt⟩ := Finset.mem_filter.mp hr
    exact ha _ (Nat.prime_of_mem_primeFactors hf) hlt
  have hD (i : Fin n) : (D i).primeFactors = odd_label_anchors a i :=
    Nat.primeFactors_prod (hpr i)
  have hpos (i : Fin n) : 0 < D i := Finset.prod_pos fun p hp => (hpr i p hp).pos
  have hs : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ D i → p ≤ T := by
    intro i hi p hp hd
    exact small i hi p ((hD i) ▸ hp.mem_primeFactors hd (hpos i).ne')
  have hl : ∀ i ∉ S, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ D i := by
    intro i hi
    obtain ⟨p,hp,hpb⟩ := large i hi
    exact ⟨p, hpr i p hp, hpb, Nat.dvd_of_mem_primeFactors (by rwa [hD])⟩
  have hfiber (d : ℕ) (hd : 1 < d) (hbd : B*d ≤ n) :
      (S.filter fun i => D i = d).card ≤ R.card := by
    let L := S.filter fun i => D i = d
    let v (i : Fin n) := 2*i.val+1
    let P := (Finset.range (2*n)).filter fun r =>
      r.Prime ∧ 3*r < 2*n ∧ a r ≤ T ∧ a r ∈ d.primeFactors
    have hcount : P.card ≤ b * d.primeFactors.card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := a)
        (fun _ h => (Finset.mem_filter.mp h).2.2.2.2) b ?_
      intro p _
      by_cases h : p ≤ T
      · refine le_trans (Finset.card_le_card ?_) (mult p h)
        intro r hr
        obtain ⟨hP, heq⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr', hp, ht, _⟩ := Finset.mem_filter.mp hP
        exact Finset.mem_filter.mpr ⟨hr', hp, ht, heq⟩
      · have hz : (P.filter fun r => a r = p) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro r hr
          obtain ⟨hP, heq⟩ := Finset.mem_filter.mp hr
          exact h (heq ▸ (Finset.mem_filter.mp hP).2.2.2.1)
        rw [hz, Finset.card_empty]
        exact Nat.zero_le _
    have bound : ∀ x ∈ L.image v, 0 < x ∧ x ≤ 2*n ∧ x.primeFactors ⊆ P := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨his, hie⟩ := Finset.mem_filter.mp hi
      refine ⟨by dsimp [v]; omega, by dsimp [v]; omega, ?_⟩
      intro r hr
      have hprime := Nat.prime_of_mem_primeFactors hr
      have hlt : 3*r < 2*n := by
        by_contra! hb
        obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hr
        change 2*i.val+1 = r*m at hm
        have hlt : m < 3 := by
          by_contra! hn
          have h := Nat.mul_le_mul_left r hn
          rw [Nat.mul_comm r 3] at h
          omega
        have hodd : Odd (r*m) := ⟨i.val,hm.symm⟩
        obtain ⟨z,hz⟩ := (Nat.odd_mul.mp hodd).2
        rw [show m = 1 by omega, mul_one] at hm
        have hem : odd_label_anchors a i = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          obtain ⟨s, hmem, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hsf,hsb⟩ := Finset.mem_filter.mp hmem
          rw [hm] at hsf
          have he := (Nat.prime_dvd_prime_iff_eq
            (Nat.prime_of_mem_primeFactors hsf) hprime).mp (Nat.dvd_of_mem_primeFactors hsf)
          omega
        have h1 : D i = 1 := by simp [D, hem]
        omega
      have mem : a r ∈ odd_label_anchors a i :=
        Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr,hlt⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hprime,hlt,small i his _ mem,by rw [← hie, hD]; exact mem⟩
    have hc := prime_support_fiber_budget (L.image v) P hk (show 0 < d by omega) hK bound hcount
    have hi : Function.Injective v := by
      intro i j hej
      dsimp [v] at hej
      omega
    rw [Finset.card_image_of_injective _ hi] at hc
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    exact hc.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact hbd)))).trans budget)
  have calcD (i j : Fin n) :
      D i ∣ j.val+1 ↔ odd_label_anchors a i ⊆ (j.val+1).primeFactors := by
    rw [← hD i, ← Nat.prod_primeFactors_dvd_iff (Nat.succ_ne_zero j.val)]
    exact Iff.of_eq (congrArg (fun x => x ∣ j.val+1)
      (show D i = ∏ p ∈ (D i).primeFactors, p by rw [hD]))
  obtain ⟨e, he⟩ := high
  obtain ⟨f, hf⟩ := tail
  obtain ⟨g, hg⟩ := divisor_matching_prime_reserve hTB D hpos S hs hl R gap hfiber
    ⟨e, fun i hi hb => (calcD _ _).mpr (he i hi hb)⟩
    ⟨f, fun i hi => (calcD _ _).mpr (hf i hi)⟩
  exact odd_prime_of_anchor_perm a ha g (fun i => (calcD _ _).mp (hg i)) G h
