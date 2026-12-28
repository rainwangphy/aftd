import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergAssignment
import AFTD.Kb.Tcs.AlternatingTverbergWeakSite
import AFTD.Kb.Tcs.AlternatingTverbergOfPrimitiveSites
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergSixOrDimFive
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_of_leftmost

Topic: combinatorics   Node: 73090858be77

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Exact tolerance additivity for all d ≥ 1 and r ≥ 2 follows if a separated nondecreasing assignment minimizing the sum of its indices always admits a separating family with a site when 7 ≤ r ≤ d+1 and the length exceeds (d+1)(r−1).
-/

set_option maxHeartbeats 1600000

/-- Exact tolerance additivity for all d ≥ 1 and r ≥ 2 follows if a separated nondecreasing assignment minimizing the sum of its indices always admits a separating family with a site when 7 ≤ r ≤ d+1 and the length exceeds (d+1)(r−1). -/
theorem alternating_tverberg_of_leftmost     (step : ∀ {d r n : ℕ}, 7 ≤ r → r ≤ d+1 → (d+1)*(r-1) < n →
      ∀ (p : Fin n → Fin d → ℝ), is_order_type_homogeneous d n p →
      ∀ (a : Fin n → Fin n), alternating_tverberg_assignment r p a →
      (∀ a' : Fin n → Fin n, alternating_tverberg_assignment r p a' →
        (∑ j, (a j).val) ≤ ∑ j, (a' j).val) →
      ∃ (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ) (s : Fin n) (c : Fin r),
        (∀ x : Fin d → ℝ, ∃ i, L i x ≤ b i) ∧
        (∀ (k : Fin n) (i : Fin r), k.val % r = i.val → b i < L i (p (a k))) ∧
        ∀ i, i ≠ c → b i < L i (p s)) :
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ t : ℕ,
      alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  classical
  apply alternating_tverberg_of_primitive_sites
  intro d r hd hr hrd _
  by_cases hr6 : r ≤ 6
  · exact (alternating_tverberg_insertion_iff hd hr).mp
      (alternating_tverberg_six_or_dim_five hd hr (.inl hr6))
  let n := alternating_tverberg_number d r 0 - 1
  by_cases small : n ≤ (d+1)*(r-1)
  · exact alternating_tverberg_simplex_site hr small
  have hn : d+1 ≤ n := by
    have : (d+1)*1 ≤ (d+1)*(r-1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have bad : ¬ alternating_tverberg_tolerant d r 0 n := by
    intro ht
    have : alternating_tverberg_number d r 0 ≤ n :=
      Nat.sInf_le (s := {m | alternating_tverberg_tolerant d r 0 m}) ht
    unfold n at *
    omega
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  let S := Finset.univ.filter (alternating_tverberg_assignment r p (n := n))
  have hi : (id : Fin n → Fin n) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,monotone_id,L,b,he,?_⟩
    intro k i h
    exact hg k i h (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)])
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun a => ∑ j, (a j).val) ⟨id,hi⟩
  have hA := (Finset.mem_filter.mp ha).2
  obtain ⟨L',b',s,c,he',hg',hs⟩ := step (by omega : 7 ≤ r) hrd (by omega : (d+1)*(r-1)<n)
    p hp a hA (fun a' ha' => hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩))
  exact alternating_tverberg_weak_site hn p hp a hA.1 L' b' he' hg' s c hs
