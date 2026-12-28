import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_join_blocks

Topic: combinatorics   Node: dfa1b402d832

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2, polynomial blocks of lengths n and m with respective degree limits k and l (both strict) give a block of length n+m with degree below k+l, provided n and k are positive.
-/

set_option maxHeartbeats 1600000
open Filter Topology

/-- For r ≥ 2, polynomial blocks of lengths n and m with respective degree limits k and l (both strict) give a block of length n+m with degree below k+l, provided n and k are positive. -/
theorem alternating_tverberg_join_blocks {r k l n m : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (hk : 0 < k) (left : alternating_tverberg_polynomial_block r k n)
    (right : alternating_tverberg_polynomial_block r l m) :
    alternating_tverberg_polynomial_block r (k+l) (n+m) := by
  classical
  obtain ⟨A,u,hu,up,az,ag⟩ := left
  obtain ⟨B,v,hv,vp,bz,bg⟩ := right
  haveI : NeZero r := ⟨by omega⟩
  let h : Fin r := ⟨n%r,Nat.mod_lt _ (by omega)⟩
  let σ : Equiv.Perm (Fin r) := (finCycle h).symm
  let C (e : ℝ) (i : Fin r) : Fin (k+l) → ℝ :=
    Fin.append (fun a : Fin k => e^(2*(k-a.val)-1) * A i a) (B (σ i))
  let w (e : ℝ) : Fin (n+m) → ℝ := Fin.append (fun j => e^2 * u j) v
  let F (e : ℝ) (i : Fin r) (x : ℝ) :=
    ∑ a : Fin (k+l), C e i a * x^a.val
  let P (i : Fin r) (x : ℝ) := ∑ a : Fin k, A i a * x^a.val
  let Q (i : Fin r) (x : ℝ) := ∑ a : Fin l, B (σ i) a * x^a.val
  have expn (e : ℝ) i x : F e i x =
      (∑ a : Fin k, e^(2*(k-a.val)-1) * A i a * x^a.val) + x^k * Q i x := by
    unfold F C Q
    rw [Fin.sum_univ_add, Finset.mul_sum]
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsmall (e : ℝ) i x : F e i (e^2*x) =
      e^(2*k-1)*(P i x + e*x^k*Q i (e^2*x)) := by
    rw [expn, mul_add, show (e^2*x)^k = e^(2*k-1)*e*x^k by
      rw [mul_pow,← pow_mul,← pow_succ,show 2*k-1+1=2*k by omega]]
    congr 1
    · unfold P
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, ← pow_mul, show 2*k-1=2*(k-a.val)-1+2*a.val by omega, pow_add]
      ring
    · ring
  have hlarge i x : F 0 i x = x^k * Q i x := by
    rw [expn,Finset.sum_eq_zero,zero_add]
    intro a _
    rw [zero_pow (by omega : 2*(k-a.val)-1 ≠ 0),zero_mul,zero_mul]
  have e1 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ (j : Fin n) (i : Fin r),
      j.val%r=i.val ∨ (j.val=0 ∧ i.val+1<r) → 0 < F e i (e^2*u j) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases ht : j.val%r=i.val ∨ (j.val=0 ∧ i.val+1<r)
    · have hc : Continuous (fun e : ℝ => P i (u j)+e*(u j)^k*Q i (e^2*u j)) := by
        unfold Q
        fun_prop
      have hpos : 0 < P i (u j)+(0:ℝ)*(u j)^k*Q i (0^2*u j) := by
        simpa only [zero_mul,add_zero] using ag j i ht
      have he := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (lt_mem_nhds hpos)
      filter_upwards [he,self_mem_nhdsWithin] with e h1 h2 _
      rw [hsmall]
      exact mul_pos (pow_pos h2 _) h1
    · exact Eventually.of_forall fun _ h' => (ht h').elim
  have e2 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ (j : Fin m) (i : Fin r),
      (n+j.val)%r=i.val → 0 < F e i (v j) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases ht : (n+j.val)%r=i.val
    · let a : Fin r := ⟨j.val%r,Nat.mod_lt _ (by omega)⟩
      have heq : a = σ i := by
        apply (finCycle h).eq_symm_apply.mpr
        apply Fin.ext
        change (j.val%r + n%r)%r = i.val
        rw [Nat.add_comm, ← Nat.add_mod,ht]
      have hq : 0 < Q i (v j) := bg j (σ i) (.inl (congrArg Fin.val heq))
      have h0 : 0 < F 0 i (v j) := by rw [hlarge]; exact mul_pos (pow_pos (vp j) _) hq
      have hc : Continuous (fun e => F e i (v j)) := by
        simp_rw [expn]
        fun_prop
      filter_upwards [(hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (lt_mem_nhds h0)] with e h1 _
      exact h1
    · exact Eventually.of_forall fun _ h' => (ht h').elim
  have e3 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ (j : Fin n) (a : Fin m), e^2*u j ≤ v a := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun a => ?_
    have hc : Continuous (fun e : ℝ => e^2*u j) := by fun_prop
    have h0 : (0:ℝ)^2*u j < v a := by simpa using vp a
    exact ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (gt_mem_nhds h0)).mono
      fun _ h' => le_of_lt h'
  obtain ⟨e,h1,h2,h3,he⟩ := (e1.and (e2.and (e3.and self_mem_nhdsWithin))).exists
  change 0 < e at he
  refine ⟨C e,w e,?_,?_,?_,?_⟩
  · intro a b hab
    cases a using Fin.addCases <;> cases b using Fin.addCases
    all_goals simp only [w,Fin.append_left,Fin.append_right]
    all_goals simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] at hab
    · exact mul_le_mul_of_nonneg_left (hu hab) (sq_nonneg _)
    · exact h3 _ _
    · omega
    · exact hv (Fin.le_def.mpr (by omega))
  · intro j
    cases j using Fin.addCases
    · simp only [w, Fin.append_left]
      exact mul_pos (pow_pos he _) (up _)
    · simp only [w, Fin.append_right]
      exact vp _
  · intro a
    cases a using Fin.addCases
    · simp only [C, Fin.append_left, ← Finset.mul_sum,az,mul_zero]
    · simp only [C, Fin.append_right]
      exact (Equiv.sum_comp σ _).trans (bz _)
  · intro j i hij
    change 0 < F e i (w e j)
    cases j using Fin.addCases
    · simp only [w, Fin.append_left]
      exact h1 _ _ hij
    · simp only [w, Fin.append_right]
      apply h2
      simp only [Fin.val_natAdd] at hij
      exact hij.resolve_right (by omega)
