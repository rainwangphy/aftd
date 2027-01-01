import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeOrderedSwitches

/-!
# odd_prime_small_group_switch

Topic: graphs   Node: 1d6efcde8b97

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For natural H ≥ 2 and K, whenever n is sufficiently large the following holds. Let S be a finite set of odd primes at most K and a assign each r in S a smaller prime below H. If each group p has reciprocal sum at most (1−1/H)/p, there is a permutation e of Fin n such that r dividing 2i+1 with r in S implies a(r) divides e(i)+1.
-/

theorem odd_prime_small_group_switch (H K : ℕ) (hH : 2 ≤ H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime ∧ a r < r ∧ a r < H ∧ r ≤ K) →
      (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1 / (r:ℝ)) ≤
        (1 - 1 / (H:ℝ)) / p) →
      ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r ∈ S, r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
  let B := Finset.Icc 1 K
  let M := ∏ t ∈ B, t
  have bound (T : Finset ℕ) (ht : T ⊆ B) : 0 < (∏ t ∈ T, t) ∧ (∏ t ∈ T, t) ≤ M :=
    ⟨Finset.prod_pos fun t h => (Finset.mem_Icc.mp (ht h)).1,
      Finset.prod_le_prod_of_subset_of_one_le' ht fun t h _ => (Finset.mem_Icc.mp h).1⟩
  refine ⟨B.card * ((M*M)*H) * H,?_⟩
  intro n hn S a prime cap
  have sb : S ⊆ B := by
    intro r hr
    obtain ⟨pr,_,_,_,_,rk⟩ := prime _ hr
    exact Finset.mem_Icc.mpr ⟨pr.pos,rk⟩
  have ab : S.image a ⊆ B := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_,_,pq,qr,_,rk⟩ := prime _ hr
    exact Finset.mem_Icc.mpr ⟨pq.pos,qr.le.trans rk⟩
  apply odd_prime_ordered_switches S a
  · intro r hr
    obtain ⟨pr,odd,pa,ar,_,_⟩ := prime _ hr
    exact ⟨pr,odd,pa,ar⟩
  intro p hp P
  obtain ⟨pp,ph⟩ : 0 < p ∧ p < H := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,_,pq,_,qh,_⟩ := prime _ hr
    exact ⟨pq.pos,qh⟩
  let G := S.filter (fun r => a r = p)
  have gsub : G ⊆ S := Finset.filter_subset _ _
  have left := bound ((S.image a).filter (fun q => q < p))
    ((Finset.filter_subset _ _).trans ab)
  have right := bound (S.filter (fun r => p < a r))
    ((Finset.filter_subset _ _).trans sb)
  have pos : 0 < P := Nat.mul_pos left.1 right.1
  have upper : P ≤ M*M := Nat.mul_le_mul left.2 right.2
  have large : G.card * (P*p) * H ≤ n :=
    le_trans (Nat.mul_le_mul_right H (Nat.mul_le_mul
      (Finset.card_le_card (gsub.trans sb)) (Nat.mul_le_mul upper ph.le))) hn
  have hH' : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have pp' : (0:ℝ) < p := by exact_mod_cast pp
  have waste : (G.card:ℝ) * ((P*p:ℕ):ℝ) ≤ (n:ℝ) / H := by
    apply (le_div_iff₀ hH').mpr
    exact_mod_cast large
  have row (r : ℕ) (hr : r ∈ G) :
      (((n/(P*r)+1)*(P*p):ℕ):ℝ) ≤ (n:ℝ)*p*(1/(r:ℝ)) + ((P*p:ℕ):ℝ) := by
    have rp : (0:ℝ) < r := by exact_mod_cast (prime _ (gsub hr)).1.pos
    rw [Nat.add_mul,Nat.one_mul,Nat.cast_add,← mul_div_assoc,mul_one]
    refine add_le_add ?_ le_rfl
    apply (le_div_iff₀ rp).mpr
    have d : n/(P*r)*(P*p)*r ≤ n*p := by
      calc
        _ = n/(P*r)*(P*r)*p := by ring
        _ ≤ _ := Nat.mul_le_mul_right p (Nat.div_mul_le_self n (P*r))
    exact_mod_cast d
  have total := Finset.sum_le_sum row
  rw [← Nat.cast_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul] at total
  have sumcap : (∑ r ∈ G, 1 / (r:ℝ)) ≤ (1 - 1 / (H:ℝ)) / p := cap _ hp
  have val := total.trans (add_le_add (mul_le_mul_of_nonneg_left sumcap
    (by positivity : 0 ≤ (n:ℝ)*p)) waste)
  rw [mul_assoc (n:ℝ) (p:ℝ),mul_div_cancel₀ _ pp'.ne'] at val
  have eq : (n:ℝ)*(1 - 1/(H:ℝ)) + (n:ℝ)/H = n := by ring
  rw [eq] at val
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos pos pp)).mpr
  rw [Finset.sum_mul]
  exact_mod_cast val
