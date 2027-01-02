import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutQuantile
import AFTD.Kb.Tcs.KneserOverlapCutNormalize

/-!
# kneser_overlap_cut_threshold

Topic: combinatorics   Node: 31664c04c572

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For finite tail families with nested rejection sections, a compatible involution, arbitrary weights and prescribed ranks, some antitone rank thresholds with the required difference bounds and complementary lower sums give no greater weighted total number of direct and dual misses.
-/

open Finset in
theorem kneser_overlap_cut_threshold {ι : Type*} [Fintype ι]
    (U : Finset ℕ) (c : ι → ι) (cc : ∀ z, c (c z) = z)
    (R : ι → ι → ℕ) (diag : ∀ z, R z z = 0) (rev : ∀ z w, R (c w) (c z) = R z w)
    (D : ι → Finset (Finset ℕ))
    (down : ∀ z w, ∀ Y ∈ D w, Y ⊆ U → ∀ X ⊆ Y, X.card + R z w ≤ Y.card → X ∈ D z)
    (j W : ι → ℕ) :
    let q := U.card
    let d (z : ι) r := (U.powersetCard r ∩ D z).card
    let raw (z : ι) := d z (j z) + (q.choose (j z) - d (c z) (q-j z))
    let fee (t : ι → ℕ) (z : ι) := (if j z < t z then 1 else 0) +
      (if j z+t (c z) < q+1 then 1 else 0)
    ∃ t : ι → ℕ, (∀ z, t z ≤ q+1) ∧ (∀ z, q+1 ≤ t z+t (c z)) ∧
      (∀ z w, t w ≤ t z+R z w) ∧
      (∑ z, W z * (q.choose (j z) * fee t z)) ≤ ∑ z, W z * raw z := by
  classical
  intro q d raw fee
  obtain ⟨M,hM,t,cap,lip,count⟩ := kneser_overlap_cut_quantile U R diag D down
  have est (z) :
      (∑ i ∈ range M, q.choose (j z) * fee (t i) z) ≤ M*raw z := by
    by_cases l : j z ≤ q
    · have a : q.choose (j z) * ((range M).filter fun i => j z < t i z).card = M*d z (j z) :=
        count z _ l
      have b : q.choose (j z) * ((range M).filter fun i => q-j z < t i (c z)).card =
          M*d (c z) (q-j z) := by
        have e := count (c z) (q-j z) (by change q-j z ≤ q; omega)
        change q.choose (q-j z) * _ = _ at e
        rw [Nat.choose_symm l] at e
        exact e
      have split := card_filter_add_card_filter_not (s := range M)
        (fun i => q-j z < t i (c z))
      have rel (i) : ¬ q-j z < t i (c z) ↔ j z + t i (c z) < q+1 := by omega
      simp only [rel,card_range] at split
      have cst := congrArg (fun r => q.choose (j z) * r) split
      rw [mul_add,b,mul_comm _ M] at cst
      unfold fee raw
      rw [← mul_sum,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,
        smul_eq_mul,mul_one,mul_one,mul_add,a,mul_add M,Nat.mul_sub]
      omega
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge l)]
  have av : (∑ i ∈ range M, ∑ z, W z * (q.choose (j z) * fee (t i) z)) ≤
      ∑ _i ∈ range M, ∑ z, W z*raw z := by
    rw [sum_comm,sum_const,card_range,smul_eq_mul,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_sum, mul_left_comm M]
    exact Nat.mul_le_mul_left _ (est z)
  obtain ⟨i,_,win⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hM.ne') av
  obtain ⟨T,a,b,g,eq⟩ := kneser_overlap_cut_normalize c cc R rev (t i) (cap i) (lip i)
  have f : fee T = fee (t i) := funext fun z => eq z (j z)
  exact ⟨T,a,b,g,by rwa [f]⟩
