import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_polynomial_site

Topic: combinatorics   Node: 9137383c97d0

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2 and n ≥ d+1 a polynomial block of length n with degree below d+1 yields an insertion witness for each prefix of length m ≤ n.
-/

set_option maxHeartbeats 1600000
open Filter Topology

/-- For r ≥ 2 and n ≥ d+1 a polynomial block of length n with degree below d+1 yields an insertion witness for each prefix of length m ≤ n. -/
theorem alternating_tverberg_polynomial_site {r d n m : ℕ} (hr : 2 ≤ r)
    (hn : d+1 ≤ n) (hm : m ≤ n) (h : alternating_tverberg_polynomial_block r (d+1) n) :
    alternating_tverberg_insertion_witness d r m := by
  classical
  obtain ⟨A,v,hv,_,hz,hg⟩ := h
  let w (e : ℝ) (j : Fin n) := v j + e*j.val
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ (j : Fin n) (i : Fin r),
      j.val%r=i.val ∨ (j.val=0 ∧ i.val+1<r) →
      0 < ∑ a : Fin (d+1), A i a * (w e j)^a.val := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases ht : j.val%r=i.val ∨ (j.val=0 ∧ i.val+1<r)
    · have hc : Continuous (fun e => ∑ a : Fin (d+1), A i a * (w e j)^a.val) := by
        unfold w
        fun_prop
      have h0 : 0 < ∑ a : Fin (d+1), A i a * (w 0 j)^a.val := by
        simpa [w] using hg j i ht
      filter_upwards [(hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (lt_mem_nhds h0)] with e h1 _
      exact h1
    · exact Eventually.of_forall fun _ h' => (ht h').elim
  obtain ⟨e,he',hep⟩ := (he.and self_mem_nhdsWithin).exists
  have hew : StrictMono (w e) := by
    intro a b hab
    exact add_lt_add_of_le_of_lt (hv hab.le)
      (mul_lt_mul_of_pos_left (by exact_mod_cast (Fin.lt_def.mp hab)) hep)
  let p (j : Fin n) (a : Fin d) := (w e j)^(a.val+1)
  have hp : is_order_type_homogeneous d n p := by
    left
    intro f
    let t (j : Fin (d+1)) := w e (f j)
    have hmat : (fun i j => Matrix.vecCons (1 : ℝ) (p (f j)) i) =
        (Matrix.vandermonde t).transpose := by
      ext i j
      cases i using Fin.cases with
      | zero => simp [Matrix.vandermonde_apply]
      | succ i => simp [Matrix.vandermonde_apply, p, t]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr ?_
    exact hew (f.strictMono (Finset.mem_Ioi.mp hj))
  let L (i : Fin r) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin d, A i a.succ • ContinuousLinearMap.proj a
  have hL (i) (x : Fin d → ℝ) : L i x = ∑ a : Fin d, A i a.succ * x a := by simp [L]
  have good (j : Fin n) i (hi : j.val%r=i.val ∨ (j.val=0 ∧ i.val+1<r)) :
      -(A i 0) < L i (p j) := by
    have h' := he' j i hi
    rw [Fin.sum_univ_succ] at h'
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ] at h'
    rw [hL,neg_lt_iff_pos_add,add_comm]
    exact h'
  let bad : Fin r := ⟨r-1,by omega⟩
  refine ⟨n,p,Fin.castLEOrderEmb hm,L,fun i => -A i 0,⟨0,by omega⟩,bad,hn,hp,?_,?_,?_⟩
  · intro x
    by_contra! h
    haveI : Nonempty (Fin r) := ⟨bad⟩
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    have hs : ∑ i, L i x = 0 := by
      simp_rw [hL]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      rw [← Finset.sum_mul,hz,zero_mul]
    rw [Finset.sum_neg_distrib,hz,neg_zero,hs] at hlt
    exact lt_irrefl _ hlt
  · exact fun j i hji => good _ _ (.inl hji)
  · intro i hi
    have hi' : i.val ≠ r-1 := fun h => hi (Fin.ext h)
    exact good _ _ (.inr ⟨rfl,by omega⟩)
