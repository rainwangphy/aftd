import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeFreshPrimeSelection
import AFTD.Kb.Tcs.OddPrimeFiveCofactorExtension
import AFTD.Kb.Tcs.OddPrimeOfAnchorPerm
import AFTD.Kb.Tcs.OddLabelAnchors

/-!
# odd_prime_of_three_fresh_counts

Topic: graphs   Node: 3b587e8bdc61

Provenance: original. Related work: OP-4714, arXiv:2612.45069 §1 and arXiv:2208.08488 Conjecture 25 and Theorem 26. The latter checks orders through 50. This sufficient condition at arbitrary order removes the matching constraints for primes with two to five odd multiples.

Let n ≥ 56 and b : ℕ → ℕ map primes r with 11r < 2n to primes, with b(3)=b(5)=2 and b(7)=3. Suppose a permutation e of Fin n sends each odd label 2i+1 divisible by such an r to an input e(i)+1 divisible by b(r). Let Q be a finite set of primes greater than three, each distinct from b(r) for all primes r with 11r < 2n. For k equal to 2, 4 and 8, suppose the number of primes r with (k+1)r < 2n ≤ 11r is at most the number of q in Q with kq ≤ n. Then every simple graph on Fin n admitting a permutation f of Fin n with the integers f(i)+1 and f(j)+1 coprime on every edge admits a permutation g with 2g(i)+1 and 2g(j)+1 coprime on every edge.
-/

theorem odd_prime_of_three_fresh_counts {n : ℕ} (hn : 56 ≤ n)
    (b : ℕ → ℕ) (hb : ∀ r : ℕ, r.Prime → 11*r < 2*n → (b r).Prime)
    (b3 : b 3 = 2) (b5 : b 5 = 2) (b7 : b 7 = 3)
    (core : ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r : ℕ, r.Prime → 11*r < 2*n →
      r ∣ 2*i.val+1 → b r ∣ (e i).val+1)
    (Q : Finset ℕ)
    (fresh : ∀ q ∈ Q, q.Prime ∧ 3 < q ∧
      ∀ r : ℕ, r.Prime → 11*r < 2*n → b r ≠ q)
    (counts : ∀ k ∈ ({2, 4, 8} : Finset ℕ),
      ((Finset.range (2*n)).filter fun r =>
        r.Prime ∧ (k+1)*r < 2*n ∧ 2*n ≤ 11*r).card ≤
      (Q.filter fun q => k*q ≤ n).card)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  classical
  let T := (Finset.range (2*n)).filter fun r =>
    r.Prime ∧ 3*r < 2*n ∧ 2*n ≤ 11*r
  obtain ⟨f, hi, hf⟩ := odd_prime_fresh_prime_selection Q counts
  let a (r : ℕ) := if h : r ∈ T then f ⟨r, h⟩ else b r
  have small (r : ℕ) (h : 11*r < 2*n) : a r = b r := by
    have hn : r ∉ T := fun hr => (not_le_of_gt h) (Finset.mem_filter.mp hr).2.2.2
    exact dif_neg hn
  have large (r : ℕ) (h : r ∈ T) : a r = f ⟨r,h⟩ := dif_pos h
  have prime (r : ℕ) (hr : r.Prime) (h : 3*r < 2*n) : (a r).Prime := by
    by_cases hsm : 11*r < 2*n
    · rw [small r hsm]
      exact hb r hr hsm
    have ht : r ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hr, h, le_of_not_gt hsm⟩
    rw [large r ht]
    exact (fresh _ (hf ⟨r,ht⟩).1).1
  have room : ∀ r : ℕ, r.Prime → 3*r < 2*n → 2*n ≤ 11*r →
      3 < a r ∧ 2*a r ≤ n ∧ (5*r < 2*n → 4*a r ≤ n) ∧ (9*r < 2*n → 8*a r ≤ n) ∧
      ∀ s : ℕ, s.Prime → 3*s < 2*n → a s = a r → s = r := by
    intro r hr h h'
    have ht : r ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hr, h, h'⟩
    rw [large r ht]
    obtain ⟨hq, h2, h4, h8⟩ := hf ⟨r,ht⟩
    refine ⟨(fresh _ hq).2.1, h2, h4, h8, ?_⟩
    intro s hs hs' he
    by_cases hx : 11*s < 2*n
    · rw [small s hx] at he
      exact ((fresh _ hq).2.2 s hs hx he).elim
    have hts : s ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hs, hs', le_of_not_gt hx⟩
    rw [large s hts] at he
    exact congrArg Subtype.val (hi he)
  have hcore : ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r : ℕ, r.Prime → 11*r < 2*n →
      r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
    obtain ⟨e, he⟩ := core
    refine ⟨e, ?_⟩
    intro i r hr h hd
    rw [small r h]
    exact he i r hr h hd
  obtain ⟨e, he⟩ := odd_prime_five_cofactor_extension hn a prime
    ((small 3 (by omega)).trans b3) ((small 5 (by omega)).trans b5)
    ((small 7 (by omega)).trans b7) room hcore
  exact odd_prime_of_anchor_perm a prime e he G h
