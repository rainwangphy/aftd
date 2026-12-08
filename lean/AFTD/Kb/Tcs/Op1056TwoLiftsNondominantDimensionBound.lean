import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateCounterexampleSmallBox
import AFTD.Kb.Tcs.Op1056UnitLocatorPrefixObstruction
import AFTD.Kb.Tcs.Op1056RecursiveTailTagCapacity
import AFTD.Kb.Tcs.Op1056RepeatedMinimumObstruction
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.Op1056PolynomialBoundedAlphabetDensity
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.C

/-!
# op1056_two_lifts_nondominant_dimension_bound

Topic: combinatorics   Node: 28305316fba6

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. For any prime p≥j+3 the one-failure locator fits if B+d≥2p. Using caps on binary, ternary and size-at-most-five digits gives 3j≤B+35 and 5j≤B+5000000. Bertrand first bounds j+3 by 5000020, allowing the proved finite 6/5 prime chain to bound j by 66. The explicit prime check on 46..66 excludes every remaining j; for j>31 the largest information alphabet is at least four.

Take t nondecreasing alphabet sizes at least two and a zero-based index j≥4 such that t=j+3. Suppose every size before j is at most t, its recursive bound fails at j, and both subsequent coordinates satisfy the recursive bound. If every positive power of the Cartesian product is well-covered, then j≤45.
-/

namespace WCPTwoLiftBounds
open Finset

theorem count_23 (t : ℕ) (a : Fin t → ℕ) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (univ.filter (fun i => a i=2)).card ≤ 4 ∧ (univ.filter (fun i => a i=3)).card ≤ 27 := by
  classical
  let full (q : ℕ):=univ.filter (fun i => a i=q)
  have bin : (full 2).card ≤ 4 := by
    by_contra! high
    exact op1056_repeated_minimum_obstruction t 2 a (by decide) lo (by change 2 < (full 2).card; omega)
      (Or.inr (by change (full 2).card ≠ 4; omega)) wc
  have below : univ.filter (fun i => a i < 3)=full 2 := by
    ext i; simp only [full,mem_filter,mem_univ,true_and]; have := lo i; omega
  refine ⟨bin,?_⟩
  by_contra! high
  let k:=(full 3).card
  change 27 < k at high
  apply op1056_mixed_repetition_budget_obstruction t 3 ((k+5)/6) a (by decide)
    (fun i => (lo i).trans' (by decide)) (by omega) _ _ wc
  · rw [below]; change 3*((k+5)/6+(full 2).card) < k; omega
  · change k ≤ 6*((k+5)/6); omega

theorem dense_lower (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    3*(j.val+1) ≤ (∑ i∈Iic j,(a i-1))+35 ∧ 5*(j.val+1) ≤ (∑ i∈Iic j,(a i-1))+5000000 := by
  classical
  let I:=Iic j
  let H (q : ℕ):=I.filter (fun i => a i=q)
  have count (q : ℕ) : (H q).card ≤ (univ.filter (fun i => a i=q)).card :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
  obtain ⟨b,c⟩:=count_23 t a lo wc
  have cb:=(count 2).trans b; have cc:=(count 3).trans c
  have how (q : ℕ) : (∑ i∈I,if a i=q then 1 else 0)=(H q).card := by simp [H,sum_boole]
  have add:=sum_le_sum (s:=I) (fun i _ => (show 3 ≤ (a i-1)+(if a i=2 then 1 else 0)+
    (if a i=2 then 1 else 0)+(if a i=3 then 1 else 0) by have := lo i; split_ifs <;> omega))
  simp only [sum_add_distrib,how,sum_const,nsmul_eq_mul] at add
  have num : I.card=j.val+1 := by simp [I]
  change 3*(j.val+1) ≤ (∑ i∈I,(a i-1))+35 ∧ 5*(j.val+1) ≤ (∑ i∈I,(a i-1))+5000000
  rw [num] at add
  norm_cast at add
  refine ⟨by omega,?_⟩
  let S:=I.filter (fun i => a i ≤ 5)
  let L:=I.filter (fun i => ¬a i ≤ 5)
  have cap : S.card ≤ 1000000 :=
    (card_le_card (show S⊆univ.filter (fun i => a i ≤ 5) from
      fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)).trans
      (op1056_polynomial_bounded_alphabet_density t 5 a lo (by decide) wc)
  have cnt : S.card+L.card=I.card:=card_filter_add_card_filter_not (s:=I) (fun i => a i ≤ 5)
  have mass : L.card*5≤∑ i∈I,(a i-1) := calc
    L.card*5 = ∑ _∈L,5 := by simp
    _ ≤ ∑ i∈L,(a i-1) := sum_le_sum (fun i hi => by have := (mem_filter.mp hi).2; omega)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega

theorem final_primes : ∀ n : Fin 67,46 ≤ n.val →
    ([53,59,61,67,71]:List ℕ).any (fun p => decide (p.Prime ∧ n.val+3 ≤ p ∧ 2*p+31 ≤ 3*n.val))=true := by decide +kernel

end WCPTwoLiftBounds

theorem op1056_two_lifts_nondominant_dimension_bound (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 4 ≤ j.val) (length : t=j.val+3) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (head : ∀ i,i < j → a i ≤ t) (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ i,j < i → 1+∑ k∈Finset.Iio i,(a k-1) ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    j.val ≤ 45 := by
  classical
  by_contra! tall
  let D:=∑ i∈Finset.Iic j,(a i-1)
  have DF : D=(∑ i∈Finset.Iio j,(a i-1))+(a j-1) := by
    change (∑ i∈Finset.Iic j,(a i-1))=_
    have eq : Finset.Iic j=insert j (Finset.Iio j) := by
      ext i
      simp only [Finset.mem_Iic,Finset.mem_insert,Finset.mem_Iio]
      exact le_iff_eq_or_lt
    rw [eq,Finset.sum_insert (by simp),add_comm]
  have squeeze (p : ℕ) (prime : p.Prime) (wide : t ≤ p) : D+1 < 2*p := by
    by_contra! fits
    apply op1056_unit_locator_prefix_obstruction t a j p lo mono (by omega) prime.two_le
      (fun k pos lt => (prime.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd pos dv).not_gt (lt.trans_le wide))).symm)
      (fun i hi => (head _ hi).trans wide) fail _ (wc (t-j.val) (by have := j.isLt; omega))
    exact op1056_recursive_tail_tag_capacity t a j tail p (by rw [←DF]; exact fits)
  obtain ⟨lb,coarse⟩:=WCPTwoLiftBounds.dense_lower t a j lo wc
  change 3*(j.val+1) ≤ D+35 at lb
  change 5*(j.val+1) ≤ D+5000000 at coarse
  obtain ⟨p,pr,low,up⟩:=Nat.exists_prime_lt_and_le_two_mul t (by omega)
  have c:=squeeze p pr low.le
  have tcap : t ≤ 5000020 := by omega
  obtain ⟨q,qp,tl,qu⟩:=WCPFinitePrimes.bounded t (by omega) tcap
  have cc:=squeeze q qp tl
  have ncap : j.val < 67 := by omega
  obtain ⟨r,_,rcheck⟩:=List.any_eq_true.mp (WCPTwoLiftBounds.final_primes ⟨j.val,ncap⟩ (by change 46 ≤ j.val; omega))
  obtain ⟨rr,rl,ru⟩:=of_decide_eq_true rcheck
  change j.val+3 ≤ r at rl
  change 2*r+31 ≤ 3*j.val at ru
  have := squeeze r rr (by omega)
  omega
