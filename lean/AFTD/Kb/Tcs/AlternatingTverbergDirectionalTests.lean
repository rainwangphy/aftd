import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests

/-!
# alternating_tverberg_directional_tests

Topic: combinatorics   Node: b6fc6890f5bf

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For a finite separated array and two different points, one can keep every prescribed strict inequality while making the test of a specified color take distinct values at the two points.
-/

set_option maxHeartbeats 2800000
open Filter Topology

/-- For a finite separated array and two different points, one can keep every prescribed strict inequality while making the test of a specified color take distinct values at the two points. -/
theorem alternating_tverberg_directional_tests {d m r : ℕ} (hr : 2 ≤ r)
    (p : Fin m → Fin d → ℝ) (P : Fin m → Fin r → Prop)
    (D : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ c i) (hg : ∀ j i, P j i → c i < D i (p j))
    (l : Fin r) (x y : Fin d → ℝ) (hne : x ≠ y) :
    ∃ (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
      (∀ z, ∃ i, L i z ≤ b i) ∧ (∀ j i, P j i → b i < L i (p j)) ∧ L l x ≠ L l y := by
  classical
  obtain ⟨F,a,hf,ha⟩ := alternating_tverberg_weak_tests hr p P D c he hg
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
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
  have empty (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (z : Fin d → ℝ)
      (e : ∑ i, (L i z - b i) = 0) : ∃ i, L i z ≤ b i := by
    by_contra! h
    exact (Finset.sum_pos (fun i _ => sub_pos.mpr (h i))
      (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨l,Finset.mem_univ _⟩)).ne' e
  by_cases h : A l x = A l y
  swap
  · exact ⟨A,b,fun z => empty A z (hz z),pos,h⟩
  let w (i : Fin r) : ℝ := (if i=l then (r : ℝ) else 0) - 1
  have w0 : ∑ i, w i = 0 := by simp [w,Finset.sum_sub_distrib]
  let L (t : ℝ) (i) := A i + (t*w i) • (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ)
  have val (t i z) : L t i z = A i z + t*w i * z k := by simp [L]
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j i, P j i → b i < L t i (p j) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases hij : P j i
    · have hcont : Continuous (fun t : ℝ => A i (p j) + t*w i * (p j) k) := by fun_prop
      have ht : b i < A i (p j) + (0:ℝ)*w i * (p j) k := by simpa using pos j i hij
      filter_upwards [(hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (lt_mem_nhds ht)] with t ht' _
      rwa [val]
    · exact Eventually.of_forall fun t h' => False.elim (hij h')
  obtain ⟨t,ht,hgt⟩ := (good.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  refine ⟨L t,b,fun z => empty _ _ ?_,ht,?_⟩
  · simp_rw [val,add_sub_right_comm (A _ _)]
    rw [Finset.sum_add_distrib,hz,← Finset.sum_mul,← Finset.mul_sum,w0]
    ring
  · rw [val,val,h]
    have hl : 0 < w l := by simp [w,hr']
    exact fun e => hk (mul_left_cancel₀ (mul_pos hgt hl).ne' (add_left_cancel e))
