import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileBudgetOfSpread
import AFTD.Kb.Tcs.ColoringProfileBudgetPositive
import AFTD.Kb.Tcs.ColoringProfileAllCommonOrPrivate
import AFTD.Kb.Tcs.ColoringProfileLargeZero
import AFTD.Kb.Tcs.ColoringProfileIntegerRadius
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileCountOfSpread
import AFTD.Kb.Tcs.ColoringProfileSpreadResidual

/-!
# coloring_profile_uniform_sunflower_optimal_sparse

Topic: information   Node: 614af36badff

Provenance: original. Related work: Toward arXiv:2612.27023, Conjecture VII.14. Compare Theorems VII.11 and VII.12 and experiment 71879. This is the sparse branch of the spread test.

Let t≥4 and c≥2 be natural numbers. There exists a real ρ>0 with cρ<1 such that xρ≤(1−(c−x)ρ)^t for each natural x<c, with equality for some natural x<c. For this same ρ and any natural q, let F : Finset (Finset (Fin q)) have cardinality t, all members of cardinality c and F.biUnion id = Finset.univ. Write b(x) for the number of rows containing x and k for the number of letters x in Fin q with b(x)=t. Assume either that for every I in F, 2tρ times the number of x in I with 2≤b(x)<t is at most one, or that t(c−k)ρ≤1. Let P = graph_indep_poly (coloring_profile_covered_graph F) with classical decidability of adjacency. Then P evaluated at −z is positive for every real 0≤z<ρ, and P evaluated at −ρ equals zero if and only if some K : Finset (Fin q) satisfies IsSunflower F K, K.card<c and K.card times ρ equals (1−(c−K.card)ρ)^t. Cast all counts to reals for the scalar inequalities.
-/

theorem coloring_profile_uniform_sunflower_optimal_sparse
    (t c : ℕ) (ht4 : 4 ≤ t) (hc : 2 ≤ c) :
    ∃ ρ : ℝ, 0 < ρ ∧ (c : ℝ) * ρ < 1 ∧
      (∀ x : ℕ, x < c → (x : ℝ) * ρ ≤ (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      (∃ x : ℕ, x < c ∧ (x : ℝ) * ρ = (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      ∀ (q : ℕ) (F : Finset (Finset (Fin q))), F.card = t →
        (∀ I ∈ F, I.card = c) → F.biUnion id = Finset.univ →
        (let b (x : Fin q) := (F.filter (fun I => x ∈ I)).card
         (∀ I ∈ F, 2*(t : ℝ)*(((I.filter (fun x => 2 ≤ b x ∧ b x < t)).card : ℝ)*ρ) ≤ 1) ∨
           (t : ℝ)*(((c : ℝ)-(Finset.univ.filter (fun x => b x = t)).card)*ρ) ≤ 1) →
        let G := coloring_profile_covered_graph F
        letI : DecidableRel G.Adj := Classical.decRel _
        let P := graph_indep_poly G
        (∀ z : ℝ, 0 ≤ z → z < ρ → 0 < P.eval (-z)) ∧
        (P.eval (-ρ) = 0 ↔ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * ρ = (1 - ((c : ℝ) - K.card) * ρ) ^ t) := by
  obtain ⟨ρ,hρ,hcρ,hcore,heq⟩ := coloring_profile_integer_radius t c (by omega) hc
  refine ⟨ρ,hρ,hcρ,hcore,heq,?_⟩
  have ht : 2 ≤ t := by omega
  intro q F hcard hs hcov hlight G P
  classical
  have hzero (z : ℝ) (hle : z ≤ ρ) (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
      (h : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
      {W : Finset (Fin q) → ℝ} (hem : W ∅ = 1)
      (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
      (hbad : W Finset.univ ≤ 0) :
      ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * z = (1 - ((c : ℝ) - K.card) * z) ^ t := by
    have hn : ¬∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t := by
      intro hx
      exact hbad.not_gt (coloring_profile_budget_positive hs hcov hz hcz hem recW
        (coloring_profile_budget_of_spread hs hcard hz hle hcρ (Or.inr ⟨ht4,hcore,hlight⟩) hx))
    obtain ⟨K,hK,hle⟩ := coloring_profile_all_common_or_private ht hs hcard hn
    rw [ColoringLong.of_sun hs hcard hcov hem recW K hK] at hbad
    exact ⟨K,hK,hle,le_antisymm (h _ hle) (sub_nonpos.mp hbad)⟩
  constructor
  · intro z hz hlt
    rcases hz.eq_or_lt with he|hz
    · subst z
      obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F 0
      have hall (A : Finset (Fin q)) : W A = 1 := by
        induction A using Finset.induction_on with
        | empty => exact hem
        | @insert x T hx ih => rw [recW T x hx,ih,zero_mul,sub_zero]
      change 0 < (graph_indep_poly (coloring_profile_covered_graph F)).eval (-0)
      rw [← hw,hall]
      norm_num
    have hsmall (x : ℕ) (hx : x < c) :
        (x : ℝ)*z < (1 - ((c : ℝ)-x)*z)^t := by
      have hx' : (x : ℝ) < c := by exact_mod_cast hx
      have hpos : 0 ≤ 1-((c : ℝ)-x)*ρ := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) hρ.le]
      exact ((mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) x)).trans
        (hcore x hx)).trans_lt (pow_lt_pow_left₀
          (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt (sub_pos.mpr hx')) _) hpos (by omega))
    have hcz := (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) c)).trans_lt hcρ
    obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F z
    change 0 < (graph_indep_poly (coloring_profile_covered_graph F)).eval (-z)
    rw [← hw]
    by_contra! hbad
    obtain ⟨K,_,hK,he⟩ := hzero z hlt.le hz hcz (fun x hx => (hsmall x hx).le) hem recW hbad
    exact (hsmall _ hK).ne he
  · obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F ρ
    change (graph_indep_poly (coloring_profile_covered_graph F)).eval (-ρ) = 0 ↔ _
    rw [← hw]
    refine ⟨fun h => hzero ρ le_rfl hρ hcρ hcore hem recW h.le,?_⟩
    rintro ⟨K,hK,_,he⟩
    rw [ColoringLong.of_sun hs hcard hcov hem recW K hK, ← he, sub_self]
