import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimePowerPrincipalCuts
import AFTD.Kb.Tcs.OddPrimeMultiplesPowerBound
import AFTD.Kb.Tcs.FinitePrimeWeightedCut

/-!
# odd_prime_power_with_overlap

Topic: graphs   Node: 33b9d455feb0

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let n ≥ 32 and H ≥ 2. Suppose a maps a finite set S of primes to primes, and the sum of r^(log(2)/log(2n) − 1) in each group p is at most (1−1/max(H,p))/p. For any subset P of the image with product u, the number A of i in Fin n with a source divisor of 2i+1 from every group in P is at most floor(n/u). If v ≥ H and some p in P satisfies p ≤ v, then A + floor(n/(uv)) ≤ floor(n/u).
-/

theorem odd_prime_power_with_overlap {n H : ℕ} (hn : 32 ≤ n) (hH : 2 ≤ H)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, r.Prime ∧ (a r).Prime)
    (cap : ∀ p ∈ S.image a,
      ∑ r ∈ S.filter (fun r => a r = p),
        (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1) ≤ (1 - 1/max (H:ℝ) (p:ℝ))/p)
    (P : Finset ℕ) (hP : P ⊆ S.image a) :
    let A := (Finset.univ.filter fun i : Fin n =>
      ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1).card
    let u := ∏ p ∈ P, p
    A ≤ n / u ∧ ∀ v : ℕ, H ≤ v → (∃ p ∈ P, p ≤ v) → A + n/(u*v) ≤ n / u := by
  intro A u
  let c := fun p : ℕ => (1 - 1/max (H:ℝ) (p:ℝ))/p
  let t := Real.log 2 / Real.log (2*(n:ℝ)) - 1
  let w := fun r : ℕ => (r:ℝ)^t
  have cp (p : ℕ) (hp : p ∈ S.image a) : 0 ≤ c p :=
    le_trans (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (cap _ hp)
  have cb (p : ℕ) (_ : p ∈ S.image a) : c p ≤ 1/(p:ℝ) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
  refine ⟨odd_prime_power_principal_cuts hn S a pr
    (fun p hp => (cap p hp).trans (cb p hp)) P hP,?_⟩
  intro v hv ex
  obtain ⟨p,hp,pv⟩ := ex
  have bound : (A:ℝ) ≤ n * ∏ q ∈ P, c q := by
    have step (d : ℕ) (_ : 0 < d) (r : ℕ) (_ : r ∈ S) :
        (n:ℝ)*w (d*r) ≤ n*w d*w r := by
      dsimp only [w]
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    have base (d : ℕ) (hd : 0 < d) :
        (∑ _i ∈ Finset.univ.filter (fun i : Fin n => d ∣ 2*i.val+1), (1:ℝ)) ≤ (n:ℝ)*w d := by
      simpa [w,t] using odd_prime_multiples_power_bound hn hd
    have z := finite_prime_weighted_cut Finset.univ (fun i : Fin n => 2*i.val+1)
      (fun _ => 1) S a (fun d => (n:ℝ)*w d) w c (by intros; norm_num)
      (fun r h => (pr r h).1) cp (fun d _ => by unfold w; positivity) step base cap P hP
    simpa [A,w] using z
  have vp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have up : 0 < u := by
    apply Finset.prod_pos
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (hP hq)
    exact (pr _ hr).2.pos
  have ur : (0:ℝ) < u := by exact_mod_cast up
  have prod : (∏ q ∈ P, c q) ≤ (1-1/(v:ℝ))/u := by
    have top : c p ≤ (1-1/(v:ℝ))/p := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine sub_le_sub_left (one_div_le_one_div_of_le ?_ ?_) 1
      · exact lt_of_lt_of_le (show (0:ℝ) < H by exact_mod_cast (show 0 < H by omega))
          (le_max_left _ _)
      · exact max_le (by exact_mod_cast hv) (by exact_mod_cast pv)
    rw [← P.prod_erase_mul c hp]
    refine le_trans (mul_le_mul (Finset.prod_le_prod
      (fun q h => cp _ (hP (Finset.mem_of_mem_erase h)))
      (fun q h => cb _ (hP (Finset.mem_of_mem_erase h)))) top (cp _ (hP hp))
      (by positivity)) ?_
    dsimp only [u]
    rw [Finset.prod_div_distrib,Finset.prod_const_one,div_mul_div_comm,one_mul,
      ← Nat.cast_prod,← Nat.cast_mul,P.prod_erase_mul (fun i => i) hp]
  apply (Nat.le_div_iff_mul_le up).mpr
  have est : (A:ℝ) + ↑(n/(u*v) : ℕ) ≤ (n:ℝ)/u := by
    refine le_trans (add_le_add (bound.trans (mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg _)))
      Nat.cast_div_le) ?_
    rw [Nat.cast_mul]
    field_simp
    linarith
  exact_mod_cast (le_div_iff₀ ur).mp est
