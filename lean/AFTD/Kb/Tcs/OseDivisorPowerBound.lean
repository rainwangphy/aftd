import AFTD.Prelude

/-!
# ose_divisor_power_bound

Topic: algorithms   Node: 1e2f9233a366

Provenance: helper lemma. Classical elementary divisor-function growth bound, used in the integer-metric case of OP-1304.

For every natural k there exists a positive natural C such that the k-th power of the number of positive divisors of each positive integer n is at most Cn.
-/

theorem ose_divisor_power_bound (k : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ n : ℕ, n≠0 → n.divisors.card^k ≤ C*n := by
  classical
  have hevent := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hevent
  let L := max 2 (T^k)
  have hL : 2 ≤ L := le_max_left .. 
  have small (e : ℕ) : (e+1)^k ≤ L*2^e := by
    by_cases hh : T≤e+1
    · have h := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(e+1))).mp (hT (e+1) hh)
      rw [one_mul] at h
      have hb : (e+1)^k ≤ 2^(e+1) := by exact_mod_cast h.le
      calc _ ≤ 2^(e+1) := hb
           _ = 2*2^e := by rw [pow_succ,Nat.mul_comm]
           _ ≤ _ := Nat.mul_le_mul_right _ hL
    · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ T) k).trans
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  let cutoff := 2^k
  let cost (p : ℕ) := if p < cutoff then L else 1
  have per (p e : ℕ) (hp : 2≤p) : (e+1)^k ≤ cost p * p^e := by
    by_cases hs : p < cutoff
    · simpa [cost,hs] using (small e).trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_left hp e))
    · have he : e+1 ≤ 2^e := by
        induction e with
        | zero => decide
        | succ m ih => rw [pow_succ]; omega
      calc _ ≤ (2^e)^k := Nat.pow_le_pow_left he k
           _ = cutoff^e := by dsimp [cutoff]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
           _ ≤ p^e := Nat.pow_le_pow_left (le_of_not_gt hs) e
           _ = _ := by simp [cost,hs]
  refine ⟨L^cutoff,by positivity,?_⟩
  intro n hn
  have hsub : n.primeFactors.filter (·<cutoff) ⊆ Finset.range cutoff :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hc : ∏ p ∈ n.primeFactors, cost p ≤ L^cutoff := by
    change (∏ p ∈ n.primeFactors, if p < cutoff then L else 1) ≤ _
    rw [←Finset.prod_filter,Finset.prod_const]
    apply Nat.pow_le_pow_right (by omega)
    simpa using Finset.card_le_card hsub
  rw [Nat.card_divisors hn,←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, cost p * p^(n.factorization p) :=
      Finset.prod_le_prod' (fun p hp => per p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ n.primeFactors, cost p) * n := by rw [Finset.prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ hc
