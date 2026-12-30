import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests

/-!
# alternating_tverberg_strict_subset_tests

Topic: combinatorics   Node: 6fbc1420cccb

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Starting condition of the sign variation method.

For a failure without an insertion witness on at least d+1 labels, one can take zero-sum affine tests strictly positive on the assigned colors, with every proper nonempty subset sum nonzero on every row and at least two strictly negative entries on each row.
-/

set_option maxHeartbeats 2500000
open Filter Topology

/-- For a failure without an insertion witness on at least d+1 labels, one can take zero-sum affine tests strictly positive on the assigned colors, with every proper nonempty subset sum nonzero on every row and at least two strictly negative entries on each row. -/
theorem alternating_tverberg_strict_subset_tests {d n r : ℕ} (hr : 2 ≤ r)
    (hn : d+1 ≤ n) (bad : ¬ alternating_tverberg_tolerant d r 0 n)
    (none : ¬ alternating_tverberg_insertion_witness d r n) :
    ∃ (p : Fin n → Fin d → ℝ) (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ),
      is_order_type_homogeneous d n p ∧ (∀ x, ∑ i, (L i x - c i) = 0) ∧
      (∀ (k : Fin n) (i : Fin r), k.val % r = i.val → c i < L i (p k)) ∧
      (∀ (k : Fin n) (S : Finset (Fin r)), S.Nonempty → S ≠ Finset.univ →
        ∑ i ∈ S, (L i (p k) - c i) ≠ 0) ∧
      ∀ (k : Fin n) (e : Fin r), ∃ i, i ≠ e ∧ L i (p k) < c i := by
  classical
  obtain ⟨p,Y,D,c,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  have hy : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)
  let P (k : Fin n) (i : Fin r) := k.val % r = i.val
  obtain ⟨F,a,hf,ha⟩ := alternating_tverberg_weak_tests hr p P D c he
    (fun k i h => hg k i h (by simp [hy]))
  let l : Fin r := ⟨0,by omega⟩
  have hpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  let A (i) := F i - (r : ℝ)⁻¹ • ∑ j, F j
  let b (i) := a i - (r : ℝ)⁻¹ * ∑ j, a j
  have ev (i) (z : Fin d → ℝ) : A i z - b i =
      F i z - a i - (r : ℝ)⁻¹ * ∑ j, (F j z - a j) := by
    simp [A,b,Finset.sum_sub_distrib]
    ring
  have pos (j i) (h : P j i) : b i < A i (p j) := by
    rw [← sub_pos,ev]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (inv_pos.mpr hpos) (hf _)).trans_le
      (sub_nonneg.mpr (ha j i h)))
  have hz (z) : ∑ i, (A i z - b i) = 0 := by
    simp_rw [ev]
    rw [Finset.sum_sub_distrib (f := fun i => F i z - a i),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ hpos.ne',one_mul,sub_self]
  let w (i : Fin r) : ℝ := (if i=l then (r : ℝ) else 0) - 1
  have w0 : ∑ i, w i = 0 := by simp [w,Finset.sum_sub_distrib]
  have wn (S : Finset (Fin r)) (h : S.Nonempty) (hu : S ≠ Finset.univ) :
      ∑ i ∈ S, w i ≠ 0 := by
    have hlo : (0:ℝ) < S.card := by exact_mod_cast (Finset.card_pos.mpr h)
    have hhi : S.card < r := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.card_lt_card (show S ⊂ Finset.univ from lt_of_le_of_ne (Finset.subset_univ S) hu)
    have hhi' : (S.card : ℝ) < r := by exact_mod_cast hhi
    by_cases hl : l ∈ S
    · simpa [w,Finset.sum_sub_distrib,Finset.sum_ite_eq',hl] using sub_ne_zero.mpr hhi'.ne'
    · simpa [w,Finset.sum_sub_distrib,Finset.sum_ite_eq',hl] using hlo.ne'
  let B (t : ℝ) (i : Fin r) := b i - t*w i
  have eval (t : ℝ) (x : Fin d → ℝ) (S : Finset (Fin r)) :
      ∑ i ∈ S, (A i x - B t i) = (∑ i ∈ S, (A i x - b i)) + t * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold B
    ring
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k i, P k i → B t i < A i (p k) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    by_cases h : P k i
    · have hc : Continuous (fun t : ℝ => b i - t*w i) := by fun_prop
      have ht : B 0 i < A i (p k) := by simpa [B] using pos k i h
      filter_upwards [(hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (gt_mem_nhds ht)] with t ht' _
      exact ht'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have nz : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (k : Fin n) (S : Finset (Fin r)),
      S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, (A i (p k) - B t i) ≠ 0 := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun S => ?_
    let y := ∑ i ∈ S, (A i (p k) - b i)
    by_cases h : y = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht hs hu
      rw [eval, show ∑ i ∈ S, (A i (p k) - b i) = 0 from h, zero_add]
      exact mul_ne_zero (show 0 < t from ht).ne' (wn S hs hu)
    · have hc : Continuous (fun t : ℝ => y + t * ∑ i ∈ S, w i) := by fun_prop
      have hx : y + 0 * ∑ i ∈ S, w i ≠ 0 := by simpa using h
      filter_upwards [(hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually_ne hx]
        with t ht _ _
      rw [eval]
      exact ht
  obtain ⟨t,ht,hu⟩ := (good.and nz).exists
  have hzero (x) : ∑ i, (A i x - B t i) = 0 := by rw [eval,hz,w0,mul_zero,add_zero]
  refine ⟨p,A,B t,hp,hzero,ht,hu,?_⟩
  intro k e
  by_contra! h
  apply none
  refine ⟨n,p,Fin.castLEOrderEmb le_rfl,A,B t,k,e,hn,hp,?_,ht,?_⟩
  · intro x
    by_contra! h'
    exact (Finset.sum_pos (fun i _ => sub_pos.mpr (h' i))
      (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨l,Finset.mem_univ _⟩)).ne' (hzero x)
  · intro i hi
    have ne : A i (p k) - B t i ≠ 0 := by
      have hs : ({i} : Finset (Fin r)) ≠ Finset.univ := by
        intro heq
        have hm : e ∈ ({i} : Finset (Fin r)) := by rw [heq]; exact Finset.mem_univ _
        exact hi (Finset.mem_singleton.mp hm).symm
      simpa using hu k {i} (Finset.singleton_nonempty _) hs
    exact (h i hi).lt_of_ne (Ne.symm (sub_ne_zero.mp ne))
