import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeExtraRounding
import AFTD.Kb.Tcs.OddPrimePairCofactorRatio
import AFTD.Kb.Tcs.OddPrimeLongCofactorCount
import AFTD.Kb.Tcs.OddPrimeShortCofactorTransfer
import AFTD.Kb.Tcs.OddPrimeLongCofactorTransfer

/-!
# odd_prime_rescaled_pair

Topic: graphs   Node: c8b76ead46df

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Fix integers H ≥ 2 and J ≥ 0. For all sufficiently large n let a map a finite set S of odd primes to primes, with reciprocal sum strictly below 1/p in every target group p. Let P,Q be disjoint sets of targets with products 2 ≤ u < v < H. Assume that at each order m ≥ J a permutation sends every requirement from P ∪ Q on 2i+1 to a divisor of the corresponding input. Let positive c and d ≥ 2 satisfy cuv ≤ n and x=c d^(log(2)/log(2n)−1) ≤ 1. For any set Y of odd integers at most 2n/d, each having a source divisor from every group in P or in Q respectively, |Y| ≤ x(floor(n/(cu))+floor(n/(cv))−floor(n/(cuv))).
-/

theorem odd_prime_rescaled_pair (H J : ℕ) (hH : 2 ≤ H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime) →
      (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) < 1/(p:ℝ)) →
      ∀ P Q : Finset ℕ, P ⊆ S.image a → Q ⊆ S.image a → Disjoint P Q →
      (∀ m : ℕ, J ≤ m → ∃ e : Equiv.Perm (Fin m),
        ∀ i, ∀ r ∈ S, a r ∈ P ∪ Q → r ∣ 2*i.val+1 → a r ∣ (e i).val+1) →
      let u := ∏ p ∈ P,p
      let v := ∏ p ∈ Q,p
      2 ≤ u → u < v → v < H → ∀ c d : ℕ, 0 < c → c*u*v ≤ n → 2 ≤ d →
      let x := (d:ℝ)^(Real.log 2 / Real.log (2*n) - 1) * c
      x ≤ 1 → ∀ Y : Finset ℕ, (∀ y ∈ Y, Odd y ∧ y ≤ 2*n/d) →
        (∀ y ∈ Y, (∀ p ∈ P, ∃ r ∈ S, a r=p ∧ r ∣ y) ∨
          (∀ p ∈ Q, ∃ r ∈ S, a r=p ∧ r ∣ y)) →
        (Y.card:ℝ) ≤ x * ↑(n/(c*u)+n/(c*v)-n/(c*u*v) : ℕ) := by
  let B := 4*(H:ℝ)+2*J+2
  have b : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨M,hM,bm,round⟩ := odd_prime_extra_rounding B b
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let η := 1/((M:ℝ)*(2*H)*(2*H))
  obtain ⟨N,hN⟩ := round η (by unfold η; positivity)
  refine ⟨N,?_⟩
  intro n hn S a pr cap P Q hP hQ dis perm u v hu hv hsmall c d hc big hd x hx Y hy sat
  have xn : 0 ≤ x := by unfold x; positivity
  rcases Y.eq_empty_or_nonempty with rfl|ne
  · rw [Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg xn (Nat.cast_nonneg _)
  let R := 2*(n:ℝ)/d
  let t := 2*n/d
  have dp : 0 < d := by omega
  have rp : (0:ℝ) < d := by exact_mod_cast dp
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have tr : (t:ℝ) ≤ R := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (α:=ℝ) (m:=2*n) (n:=d))
  have rt : R < (t:ℝ)+1 := by
    apply (div_lt_iff₀ rp).mpr
    rw [mul_comm _ (d:ℝ)]
    unfold t
    exact_mod_cast Nat.lt_mul_div_succ (2*n) dp
  have xe : x*(n/(c:ℝ)) = (n:ℝ)*(d:ℝ)^(Real.log 2 / Real.log (2*n) - 1) := by
    unfold x
    rw [mul_assoc,mul_div_cancel₀ _ cp.ne',mul_comm]
  obtain ⟨deep,shallow⟩ := hN n hn d hd
  rcases le_total R (M:ℝ) with low|high
  · apply odd_prime_short_cofactor_transfer hc hu hv big hsmall hM
      (show t ≤ M by exact_mod_cast tr.trans low) x xn
    · rw [xe]
      exact tr.trans (shallow low)
    exact odd_prime_pair_cofactor_ratio Y ne t hy S a pr cap P Q hP hQ sat hu hv
  let m := t/2+1
  have mb : t < 2*m ∧ 2*m ≤ t+2 := by unfold m; omega
  have mb1 : (t:ℝ)+1 ≤ 2*m := by exact_mod_cast mb.1
  have mb2 : 2*(m:ℝ) ≤ t+2 := by exact_mod_cast mb.2
  have jm : J ≤ m := by
    have h : 2*(J:ℝ) ≤ B := by dsimp only [B]; linarith only [hp]
    exact_mod_cast (show (J:ℝ) ≤ m by linarith only [h,bm,high,rt,mb1])
  obtain ⟨e,he⟩ := perm m jm
  have pp (p : ℕ) (h : p ∈ P ∪ Q) : p.Prime := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.union_subset hP hQ h)
    exact (pr r hr).2.2
  apply odd_prime_long_cofactor_transfer (m:=m) hc hu hv x xn hx
  · rw [xe]
    have me : (m:ℝ) ≤ (n:ℝ)/d + 1 := by
      dsimp only [R] at tr
      rw [mul_div_assoc] at tr
      linarith only [tr,mb2]
    have uh : (u:ℝ) ≤ H := by exact_mod_cast hv.le.trans hsmall.le
    have b1 : 3*(u:ℝ)+1 ≤ B := by
      dsimp only [B]
      linarith only [hp,uh,Nat.cast_nonneg (α:=ℝ) J]
    exact le_trans (by linarith only [me,b1] : (m:ℝ)+3*u ≤ n/(d:ℝ)+B) (deep high)
  exact odd_prime_long_cofactor_count Y (fun y h => ⟨(hy _ h).1,(hy _ h).2.trans_lt mb.1⟩)
    S a P Q pp dis sat e he
