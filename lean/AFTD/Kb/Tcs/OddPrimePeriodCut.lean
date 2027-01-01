import AFTD.Prelude

/-!
# odd_prime_period_cut

Topic: graphs   Node: e2acf83d0c2e

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let S be a finite set of odd primes assigned by a to natural targets, and P a subset of the image. Suppose every source assigned to P divides D, and for each p in P the reciprocal sum in group p is at most c(p). The count of i in [0,D) with a divisor of 2i+1 from each group of P is at most D times the product of c(p) over P.
-/

theorem odd_prime_period_cut (D : ℕ) (S : Finset ℕ) (a : ℕ → ℕ)
    (P : Finset ℕ) (pr : ∀ r ∈ S, r.Prime ∧ 2 < r) (h : P ⊆ S.image a)
    (period : ∀ r ∈ S, a r ∈ P → r ∣ D) (c : ℕ → ℝ)
    (cap : ∀ p ∈ P, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) ≤ c p) :
    (((Finset.range D).filter fun i => ∀ p ∈ P,
      ∃ r ∈ S, a r = p ∧ r ∣ 2*i+1).card : ℝ) ≤ D * ∏ p ∈ P, c p := by
  let A (T : Finset ℕ) (d : ℕ) := (Finset.range D).filter fun i =>
    d ∣ 2*i+1 ∧ ∀ p ∈ T, ∃ r ∈ S, a r = p ∧ r ∣ 2*i+1
  have cp (p : ℕ) (hp : p ∈ P) : 0 < c p := by
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp (h hp)
    refine lt_of_lt_of_le ?_ (cap p hp)
    refine Finset.sum_pos ?_ ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩⟩
    intro q hq
    have qp : (0:ℝ) < q := by exact_mod_cast (pr _ (Finset.mem_filter.mp hq).1).1.pos
    exact one_div_pos.mpr qp
  have est (T : Finset ℕ) (sub : T ⊆ P) (d : ℕ) (hd : 0 < d)
      (dv : d ∣ D) (odd : d.Coprime 2) (cop : ∀ r ∈ S, a r ∈ T → d.Coprime r) :
      ((A T d).card : ℝ) ≤ (D:ℝ)/d * ∏ p ∈ T, c p := by
    induction T using Finset.induction_on generalizing d with
    | empty =>
      have cnt : (A ∅ d).card ≤ D/d := by
        rw [← Finset.card_range (D/d)]
        apply Finset.card_le_card_of_injOn (fun i : ℕ => i/d)
        · intro i hi
          apply Finset.mem_range.mpr
          rw [Nat.div_lt_iff_lt_mul hd,Nat.div_mul_cancel dv]
          exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        intro i hi j hj he
        have hc : 2*i+1 ≡ 2*j+1 [MOD d] :=
          (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hi).2.1).trans
            (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hj).2.1).symm
        have hm := Nat.ModEq.cancel_left_of_coprime odd (Nat.ModEq.add_right_cancel' 1 hc)
        rw [← Nat.mod_add_div i d,← Nat.mod_add_div j d]
        exact congrArg₂ (· + ·) (show i % d = j % d from hm) (congrArg (d * ·) he)
      rw [Finset.prod_empty,mul_one]
      apply (le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp cnt
    | @insert p T np ih =>
      have hp := sub (Finset.mem_insert_self p T)
      have st : T ⊆ P := fun _ hq => sub (Finset.mem_insert_of_mem hq)
      let G := S.filter (fun r => a r = p)
      have cover : A (insert p T) d ⊆ G.biUnion (fun r => A T (d*r)) := by
        intro i hi
        obtain ⟨hi,hdv,all⟩ := Finset.mem_filter.mp hi
        obtain ⟨r,hr,heq,hdr⟩ := all p (Finset.mem_insert_self p T)
        have hc := cop _ hr (by rw [heq]; simp)
        refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,heq⟩,?_⟩
        exact Finset.mem_filter.mpr ⟨hi,hc.mul_dvd_of_dvd_of_dvd hdv hdr,
          fun q hq => all _ (Finset.mem_insert_of_mem hq)⟩
      let L := (D:ℝ)/d * ∏ q ∈ T, c q
      have hL : 0 ≤ L := by
        unfold L
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun q hq => (cp q (st hq)).le)
      have row (r : ℕ) (hr : r ∈ G) : ((A T (d*r)).card : ℝ) ≤ L*(1/(r:ℝ)) := by
        obtain ⟨hr,heq⟩ := Finset.mem_filter.mp hr
        have cg (q : ℕ) (hq : q ∈ S) (hqT : a q ∈ T) : (d*r).Coprime q := by
          apply Nat.Coprime.mul_left (cop q hq (Finset.mem_insert_of_mem hqT))
          apply (Nat.coprime_primes (pr _ hr).1 (pr _ hq).1).mpr
          intro e
          subst q
          exact np (heq ▸ hqT)
        have hc := cop _ hr (by rw [heq]; simp)
        have dd := hc.mul_dvd_of_dvd_of_dvd dv (period _ hr (by rw [heq]; exact hp))
        have r2 := (Nat.coprime_primes (pr _ hr).1 Nat.prime_two).mpr (pr _ hr).2.ne'
        refine (ih st (d*r) (Nat.mul_pos hd (pr _ hr).1.pos) dd
          (Nat.Coprime.mul_left odd r2) cg).trans_eq ?_
        rw [Nat.cast_mul,div_mul_eq_div_div]
        unfold L
        ring
      calc
        _ ≤ ∑ r ∈ G, ((A T (d*r)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
        _ ≤ ∑ r ∈ G, L*(1/(r:ℝ)) := Finset.sum_le_sum row
        _ ≤ L*c p := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (cap p hp) hL
        _ = _ := by rw [Finset.prod_insert np]; unfold L; ring
  simpa only [A,one_dvd,true_and,Nat.cast_one,div_one] using
    est P (Finset.Subset.refl _) 1 (by decide) (one_dvd _) (by decide) (by simp)
