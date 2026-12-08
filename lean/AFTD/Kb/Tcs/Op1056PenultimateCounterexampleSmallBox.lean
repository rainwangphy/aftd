import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateSmallBoxOfLocalPrimeIntervals
import AFTD.Kb.Tcs.Op1056LargeAlphabetPenultimateObstruction
import AFTD.Kb.Tcs.Op1056PolynomialBoundedAlphabetDensity
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_penultimate_counterexample_small_box

Topic: combinatorics   Node: 09714330fab3

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. The rough modulus disposes of all largest digits at least 161 which dominate dimension. Otherwise at most a million alphabets have size at most five, so the elementary doubling prime bound makes every remaining parameter smaller than 5,000,020. Seventy-one directly certified primes cover the relative intervals through that endpoint.

Let n≥2 be a natural integer. Let a be a nondecreasing list of n+2 natural alphabet sizes indexed 0 through n+1, with every size at least two. Define d=a(n), q=a(n+1), and B=sum of a(i)-1 over i<n. Assume d≤B, q≥B+d, and well-coveredness of every positive graph power of the Cartesian product of the n+2 complete graphs of these sizes. Then n≤62, every a(i) for i<n is strictly smaller than max(n+2,25), 5q<12 max(n+2,25), and q≤153.
-/

namespace WCPFinitePrimes

private theorem join (l p : ℕ) (prime : p.Prime) (room : 5*p≤6*l)
    (later : ∀ x : ℕ,p+1≤x → x≤5000020 → ∃ v : ℕ,v.Prime ∧ x≤v ∧ 5*v≤6*x) :
    ∀ x : ℕ,l≤x → x≤5000020 → ∃ v : ℕ,v.Prime ∧ x≤v ∧ 5*v≤6*x := by
  intro x hx hu
  by_cases le : x≤p
  · exact ⟨p,prime,le,by omega⟩
  · exact later x (by omega) hu

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem bounded : ∀ x : ℕ,25≤x → x≤5000020 → ∃ p : ℕ,p.Prime ∧ x≤p ∧ 5*p≤6*x := by
  apply join _ 29 (by norm_num1) (by decide)
  apply join _ 31 (by norm_num1) (by decide)
  apply join _ 37 (by norm_num1) (by decide)
  apply join _ 43 (by norm_num1) (by decide)
  apply join _ 47 (by norm_num1) (by decide)
  apply join _ 53 (by norm_num1) (by decide)
  apply join _ 61 (by norm_num1) (by decide)
  apply join _ 73 (by norm_num1) (by decide)
  apply join _ 83 (by norm_num1) (by decide)
  apply join _ 97 (by norm_num1) (by decide)
  apply join _ 113 (by norm_num1) (by decide)
  apply join _ 131 (by norm_num1) (by decide)
  apply join _ 157 (by norm_num1) (by decide)
  apply join _ 181 (by norm_num1) (by decide)
  apply join _ 211 (by norm_num1) (by decide)
  apply join _ 251 (by norm_num1) (by decide)
  apply join _ 293 (by norm_num1) (by decide)
  apply join _ 349 (by norm_num1) (by decide)
  apply join _ 419 (by norm_num1) (by decide)
  apply join _ 503 (by norm_num1) (by decide)
  apply join _ 601 (by norm_num1) (by decide)
  apply join _ 719 (by norm_num1) (by decide)
  apply join _ 863 (by norm_num1) (by decide)
  apply join _ 1033 (by norm_num1) (by decide)
  apply join _ 1237 (by norm_num1) (by decide)
  apply join _ 1483 (by norm_num1) (by decide)
  apply join _ 1777 (by norm_num1) (by decide)
  apply join _ 2131 (by norm_num1) (by decide)
  apply join _ 2557 (by norm_num1) (by decide)
  apply join _ 3067 (by norm_num1) (by decide)
  apply join _ 3677 (by norm_num1) (by decide)
  apply join _ 4409 (by norm_num1) (by decide)
  apply join _ 5281 (by norm_num1) (by decide)
  apply join _ 6337 (by norm_num1) (by decide)
  apply join _ 7603 (by norm_num1) (by decide)
  apply join _ 9109 (by norm_num1) (by decide)
  apply join _ 10909 (by norm_num1) (by decide)
  apply join _ 13063 (by norm_num1) (by decide)
  apply join _ 15671 (by norm_num1) (by decide)
  apply join _ 18803 (by norm_num1) (by decide)
  apply join _ 22549 (by norm_num1) (by decide)
  apply join _ 27059 (by norm_num1) (by decide)
  apply join _ 32467 (by norm_num1) (by decide)
  apply join _ 38959 (by norm_num1) (by decide)
  apply join _ 46751 (by norm_num1) (by decide)
  apply join _ 56101 (by norm_num1) (by decide)
  apply join _ 67307 (by norm_num1) (by decide)
  apply join _ 80761 (by norm_num1) (by decide)
  apply join _ 96911 (by norm_num1) (by decide)
  apply join _ 116293 (by norm_num1) (by decide)
  apply join _ 139547 (by norm_num1) (by decide)
  apply join _ 167449 (by norm_num1) (by decide)
  apply join _ 200929 (by norm_num1) (by decide)
  apply join _ 241093 (by norm_num1) (by decide)
  apply join _ 289309 (by norm_num1) (by decide)
  apply join _ 347167 (by norm_num1) (by decide)
  apply join _ 416593 (by norm_num1) (by decide)
  apply join _ 499903 (by norm_num1) (by decide)
  apply join _ 599869 (by norm_num1) (by decide)
  apply join _ 719839 (by norm_num1) (by decide)
  apply join _ 863803 (by norm_num1) (by decide)
  apply join _ 1036561 (by norm_num1) (by decide)
  apply join _ 1243859 (by norm_num1) (by decide)
  apply join _ 1492627 (by norm_num1) (by decide)
  apply join _ 1791121 (by norm_num1) (by decide)
  apply join _ 2149331 (by norm_num1) (by decide)
  apply join _ 2579191 (by norm_num1) (by decide)
  apply join _ 3094991 (by norm_num1) (by decide)
  apply join _ 3713929 (by norm_num1) (by decide)
  apply join _ 4456709 (by norm_num1) (by decide)
  apply join _ 5348041 (by norm_num1) (by decide)
  intro x hx hu; omega

end WCPFinitePrimes

namespace WCPStable
open WCPSquare WCPShortLift
theorem box (n : ℕ) (hn : 2 ≤ n)
    (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (sq : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2))
    (counts : (Finset.univ.filter (fun i => info a i=2)).card ≤ 4 ∧ (Finset.univ.filter (fun i => info a i=3)).card ≤ 27)
    (small : (Finset.univ.filter (fun i => info a i ≤ 5)).card ≤ 1000000) :
    n ≤ 62 ∧ (∀ i,info a i < max (n+2) 25) ∧ 5*check₂ a < 12*max (n+2) 25 ∧ check₂ a ≤ 153 := by
  classical
  let h : Fin n:=⟨n-1,by omega⟩
  let A:=info a h
  let B:=∑ i,(info a i-1)
  have hv : h.val=n-1:=rfl
  have hi (i : Fin n) : info a i ≤ A := mono (show i.castSucc.castSucc ≤ h.castSucc.castSucc by
    change i.val ≤ h.val; have:=i.isLt; omega)
  have split : A < 161 ∨ A < n+2 := by
    by_contra! bad
    exact op1056_large_alphabet_penultimate_obstruction n hn a lo mono fail last h hv bad.1 bad.2 sq
  let S:=Finset.univ.filter (fun i => info a i ≤ 5)
  change S.card ≤ 1000000 at small
  have sumI : (∑ i : Fin n,if info a i ≤ 5 then 1 else 0)=S.card := by simp [S,Finset.sum_boole]
  have enough : 5*n ≤ B+5*S.card := by
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      (show 5 ≤ (info a i-1)+5*(if info a i ≤ 5 then 1 else 0) by split_ifs <;> omega))
    rw [Finset.sum_add_distrib,←Finset.mul_sum,sumI] at H
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,B,Nat.mul_comm] using H
  have width : n+2 ≤ 5000020 := by
    by_contra! long
    have lim : A ≤ n+2 := by omega
    obtain ⟨p,pr,lp,pu⟩:=Nat.exists_prime_lt_and_le_two_mul (n+1) (by omega)
    have key := prime a hn lo mono fail pr (by omega) (fun i => (hi i).trans (by omega))
    change B+check₁ a ≤ check₂ a at last
    exact key (by omega) sq
  have cap (i : Fin n) : info a i ≤ 5000020 := (hi i).trans (by omega)
  exact WCPStable.local_box 5000020 WCPFinitePrimes.bounded
    n hn a lo mono fail last (by decide) width cap sq counts

theorem small_count {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (Finset.univ.filter (fun i => info a i ≤ 5)).card ≤ 1000000 := by
  classical
  have low := op1056_polynomial_bounded_alphabet_density (n+2) 5 a lo (by decide) wc
  apply le_trans _ low
  apply Finset.card_le_card_of_injOn (fun i => i.castSucc.castSucc)
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h; exact Fin.ext (congrArg (fun z : Fin (n+2) => z.val) h)
end WCPStable

open WCPSquare WCPShortLift

theorem op1056_penultimate_counterexample_small_box (n : ℕ) (hn : 2 ≤ n)
    (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    n ≤ 62 ∧ (∀ i,info a i < max (n+2) 25) ∧ 5*check₂ a < 12*max (n+2) 25 ∧ check₂ a ≤ 153 := by
  exact WCPStable.box n hn a lo mono fail last (wc 2 (by decide)) (WCPShortLift.caps a lo wc) (WCPStable.small_count a lo wc)
