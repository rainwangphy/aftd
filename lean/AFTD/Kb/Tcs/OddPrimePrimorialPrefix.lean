import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeOrderedSwitches

/-!
# odd_prime_primorial_prefix

Topic: graphs   Node: 3c12e20c20fb

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Explicit positive range for a fixed injective rule on a growing set of prime divisors.

Let S be any finite set of odd primes and let a be a map on naturals taking the elements of S injectively to smaller primes. Assume n is at least a(r) times the product of S for every r in S. Then some permutation e of Fin n sends every i with r in S dividing 2i+1 to an index with a(r) dividing e(i)+1.
-/

theorem odd_prime_primorial_prefix {n : ℕ} (S : Finset ℕ) (a : ℕ → ℕ)
    (prime : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime ∧ a r < r)
    (inj : Set.InjOn a ↑S)
    (large : ∀ r ∈ S, a r * (∏ t ∈ S, t) ≤ n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r ∈ S, r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
  classical
  apply odd_prime_ordered_switches S a prime
  intro p hp
  obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp hp
  obtain ⟨pr,_,pp,lt⟩ := prime _ hr
  rw [eq] at pp lt
  let L := S.filter (fun s => a s < p)
  let H := S.filter (fun s => p < a s)
  have one : S.filter (fun s => a s = p) = {r} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => inj h.1 hr (h.2.trans eq.symm),by rintro rfl; exact ⟨hr,eq⟩⟩
  have hun : L ∪ H = S.erase r := by
    ext t
    simp only [L,H,Finset.mem_union,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro (⟨ht,hl⟩ | ⟨ht,hl⟩) <;> exact ⟨by intro h; subst t; omega,ht⟩
    rintro ⟨hne,ht⟩
    have hneq : a t ≠ p := fun h => hne (inj ht hr (h.trans eq.symm))
    rcases hneq.lt_or_gt with h|h
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨ht,h⟩
  have hd : Disjoint L H := Finset.disjoint_left.mpr fun _ hL hH =>
    (Finset.mem_filter.mp hL).2.not_ge (Finset.mem_filter.mp hH).2.le
  let P := (∏ q ∈ L.image a, q) * ∏ t ∈ H, t
  have hP : 0 < P := by
    apply Nat.mul_pos
    · refine Finset.prod_pos fun q hq => ?_
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
      exact (prime _ (Finset.mem_filter.mp ht).1).2.2.1.pos
    exact Finset.prod_pos fun t ht => (prime _ (Finset.mem_filter.mp ht).1).1.pos
  have lim : P*r ≤ ∏ t ∈ S, t := by
    have hi : Set.InjOn a ↑L := inj.mono (by
      intro t ht
      exact (Finset.mem_filter.mp ht).1)
    have le : (∏ q ∈ L.image a, q) ≤ ∏ t ∈ L, t := by
      rw [Finset.prod_image hi]
      exact Finset.prod_le_prod' (fun t ht => (prime _ (Finset.mem_filter.mp ht).1).2.2.2.le)
    refine le_trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_right _ le)) ?_
    rw [← Finset.prod_union hd,hun,Finset.prod_erase_mul _ _ hr]
  have lo : p ≤ n/(P*r) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hP pr.pos)).mpr
    rw [← eq]
    exact (Nat.mul_le_mul_left _ lim).trans (large r hr)
  dsimp only
  rw [one,Finset.sum_singleton,Finset.filter_image]
  change n/(P*r)+1 ≤ n/(P*p)
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hP pp.pos)).mpr
  let k := n/(P*r)
  calc
    (k+1)*(P*p) = (k*p+p)*P := by ring
    _ ≤ (k*p+k)*P := Nat.mul_le_mul_right _ (Nat.add_le_add_left lo _)
    _ = k*((p+1)*P) := by ring
    _ ≤ k*(r*P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lt)
    _ = k*(P*r) := by ring
    _ ≤ n := Nat.div_mul_le_self _ _
