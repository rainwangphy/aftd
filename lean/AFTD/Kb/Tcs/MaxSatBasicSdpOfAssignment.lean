import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.WeightedSatFormulaWeight
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.MaxSatBasicSdpValue
import AFTD.Kb.Tcs.MaxSatWeightAsSum

/-!
# max_sat_basic_sdp_of_assignment

Topic: approximation   Node: abe8ab48a86e

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2, the embedding of global assignments immediately after Figure 1.

Every Boolean assignment σ to the n variables of a weighted SAT formula F admits a feasible solution D of the basic SDP with max_sat_basic_sdp_value D = weighted_sat_formula_weight F σ.
-/

theorem max_sat_basic_sdp_of_assignment {n : ℕ} (F : List (WeightedSatClause n))
    (σ : Fin n → Bool) : ∃ D : max_sat_basic_sdp_solution F,
      max_sat_basic_sdp_value D = weighted_sat_formula_weight F σ := by
  classical
  let R : Fin (n+1) → ℝ := Pi.single 0 1
  let v := fun i => if σ i then -R else R
  have hu : dotProduct R R = 1 := by simp [R]
  have hv (i : Fin n) : dotProduct (v i) (v i) = 1 := by
    dsimp [v]
    split <;> simp [hu]
  let A := fun (j : Fin F.length) (r : Fin (F.get j).lits.length) =>
    σ ((F.get j).lits.get r).1
  let μ := fun (j : Fin F.length) (α : Fin (F.get j).lits.length → Bool) =>
    if α = A j then (1 : ℝ) else 0
  have mass (j : Fin F.length) (p : (Fin (F.get j).lits.length → Bool) → Prop)
      [DecidablePred p] :
      (∑ α, if p α then μ j α else 0) = if p (A j) then 1 else 0 := by
    rw [Finset.sum_eq_single (A j)]
    · simp [μ]
    · intro b _ h
      simp [μ, h]
    · simp
  let D : max_sat_basic_sdp_solution F :=
    { root := R
      vec := v
      μ := μ
      root_unit := hu
      vec_unit := hv
      nonneg := by intro j α; simp [μ]; split <;> norm_num
      total := by intro j; simp [μ]
      first := by
        intro j r
        rw [mass j (fun α => α r = true)]
        cases e : σ ((F.get j).lits.get r).1 <;> simp only [A, v, e] <;> norm_num [hu]
      second := by
        intro j r s
        rw [mass j (fun α => α r ≠ α s)]
        cases e : σ ((F.get j).lits.get r).1 <;>
          cases e' : σ ((F.get j).lits.get s).1 <;> simp only [A, v, e, e'] <;> norm_num [hu] }
  refine ⟨D, ?_⟩
  rw [max_sat_weight_as_sum, max_sat_basic_sdp_value]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [D]
  rw [mass j (fun α => ∃ r, α r = ((F.get j).lits.get r).2)]
  simp [A, mul_ite]
