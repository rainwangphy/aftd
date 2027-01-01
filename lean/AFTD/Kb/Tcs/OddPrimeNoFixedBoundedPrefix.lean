import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDensePair
import AFTD.Kb.Tcs.OddPrimeUniformRounding
import AFTD.Kb.Tcs.OddPrimeTwoRowObstruction
import AFTD.Kb.Tcs.OddPrimePadGroup
import AFTD.Kb.Tcs.OddPrimeScaleBounds
import AFTD.Kb.Tcs.OddPrimePrefixContraction

/-!
# odd_prime_no_fixed_bounded_prefix

Topic: graphs   Node: 9313bf44ea86

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25 and arXiv:2612.45069 §1. Obstruction to a proposed prime-by-prime transfer with a fixed map of bounded multiplicity.

Let b and N be natural numbers and let a be a function from naturals to naturals taking each odd prime to a prime, with at most b odd primes mapping to any one value. There exists n ≥ N for which no permutation e of Fin n has the following property. For every i and every prime r with r² < 2n dividing 2i+1, a(r) divides e(i)+1.
-/

theorem odd_prime_no_fixed_bounded_prefix (b N : ℕ) (a : ℕ → ℕ)
    (ha : ∀ r : ℕ, r.Prime → 2 < r → (a r).Prime)
    (hb : ∀ p : ℕ, ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ 2 < r ∧ a r = p) → R.card ≤ b) :
    ∃ n : ℕ, N ≤ n ∧ ¬ ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n, ∀ r : ℕ,
      r.Prime → r*r < 2*n → r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
  by_contra h
  have perm (n : ℕ) (hn : N ≤ n) : ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n, ∀ r : ℕ,
      r.Prime → r*r < 2*n → r ∣ 2*i.val+1 → a r ∣ (e i).val+1 :=
    Classical.byContradiction fun bad => h ⟨n,hn,bad⟩
  have contract := odd_prime_prefix_contraction N a perm
  obtain ⟨ε,he,M,uniform⟩ := odd_prime_uniform_rounding b
  obtain ⟨p,q,hp,hq,hbig,hpq,hcomp,groups⟩ :=
    odd_prime_dense_pair b (N+2*M+4) ε he a
      (fun r hr ho => ⟨ha _ hr ho,contract _ hr ho⟩) hb
  have group (t : ℕ) (ht : t ∈ ({p,q} : Finset ℕ)) :
      ∃ R : Fin b → ℕ, (∀ i, 0 < R i → (R i).Prime ∧ a (R i) = t ∧ t ≤ R i) ∧
        (∀ i j, 0 < R i → R i = R j → i = j) ∧
        (∀ i, (t:ℝ)/R i ∈ Set.Icc (0:ℝ) 1) ∧
        1-ε ≤ ∑ i, (t:ℝ)/R i := by
    obtain ⟨A,hA,hm⟩ := groups t ht
    have hle (r : ℕ) (hr : r ∈ A) : t ≤ r := by
      obtain ⟨pr,ho,eq⟩ := hA _ hr
      rw [← eq]
      exact contract _ pr ho
    obtain ⟨R,hR,hinj,hbox,hsum⟩ := odd_prime_pad_group A (hb t A hA) hle
    refine ⟨R,?_,hinj,hbox,hm.trans_eq hsum⟩
    intro i hi
    have hu := hR i hi
    exact ⟨(hA _ hu).1,(hA _ hu).2.2,hle _ hu⟩
  obtain ⟨R,hR,ir,br,mr⟩ := group p (by simp)
  obtain ⟨S,hS,js,bs,ms⟩ := group q (by simp)
  obtain ⟨m,hm,k,total,good⟩ :=
    uniform (fun i => p / (R i:ℝ)) (fun j => q / (S j:ℝ)) br bs mr ms
  let n := m*(p*q)-1
  have mp : p ≤ m*(p*q) := (Nat.le_mul_of_pos_right _ hq.pos).trans
    (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨e,he'⟩ := perm n (by unfold n; omega)
  have cost : n / (p*q) < ∑ i, ∑ j, k i j := by
    apply lt_of_lt_of_le _ total
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hp.pos hq.pos)]
    unfold n
    omega
  refine odd_prime_two_row_obstruction (M := M) hp hq hpq.ne a R S ir js k cost ?_ e he'
  intro i j hij
  obtain ⟨le,h1,h2,h3⟩ := good i j hij
  have hi : 0 < R i := Nat.pos_of_ne_zero (by intro hz; norm_num [hz] at h2)
  have hj : 0 < S j := Nat.pos_of_ne_zero (by intro hz; norm_num [hz] at h3)
  obtain ⟨pri,ai,li⟩ := hR _ hi
  obtain ⟨psj,aj,lj⟩ := hS _ hj
  obtain ⟨u,v,w⟩ := odd_prime_scale_bounds (m := m) (by omega) hpq hcomp li lj hij h1 h2 h3
  exact ⟨pri,psj,ai,aj,by omega,by omega,u,v,le,w⟩
