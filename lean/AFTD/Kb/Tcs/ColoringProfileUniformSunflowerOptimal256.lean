import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRowCutoff
import AFTD.Kb.Tcs.ColoringProfileRowZero
import AFTD.Kb.Tcs.ColoringProfileLargeZero
import AFTD.Kb.Tcs.ColoringProfileIntegerRadius
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_uniform_sunflower_optimal_256

Topic: information   Node: 3616db6990a1

Provenance: original. Related work: arXiv:2612.27023, Conjecture VII.14 for t ≥ 256. Strengthens coloring_profile_uniform_sunflower_optimal_large by a whole-row deletion estimate that records the missing incidence in every neighboring row.

For all natural t ≥ 256 and c ≥ 2 there exists a real ρ > 0 with cρ < 1 such that every natural x < c satisfies xρ ≤ (1 − (c−x)ρ)^t and at least one gives equality. For that same ρ, for every natural q and family F of t distinct c-element subsets covering Fin q, the independence polynomial P of the graph joining distinct symbols in a common row satisfies P(−z)>0 for every real 0 ≤ z < ρ. Also P(−ρ)=0 if and only if F is a sunflower with a common core of size x < c satisfying xρ = (1 − (c−x)ρ)^t. All numerical factors in the inequalities are real.
-/

theorem coloring_profile_uniform_sunflower_optimal_256
    (t c : ℕ) (ht : 256 ≤ t) (hc : 2 ≤ c) :
    ∃ ρ : ℝ, 0 < ρ ∧ (c : ℝ) * ρ < 1 ∧
      (∀ x : ℕ, x < c → (x : ℝ) * ρ ≤ (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      (∃ x : ℕ, x < c ∧ (x : ℝ) * ρ = (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      ∀ (q : ℕ) (F : Finset (Finset (Fin q))), F.card = t →
        (∀ I ∈ F, I.card = c) → F.biUnion id = Finset.univ →
        let G := coloring_profile_covered_graph F
        letI : DecidableRel G.Adj := Classical.decRel _
        let P := graph_indep_poly G
        (∀ z : ℝ, 0 ≤ z → z < ρ → 0 < P.eval (-z)) ∧
        (P.eval (-ρ) = 0 ↔ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * ρ = (1 - ((c : ℝ) - K.card) * ρ) ^ t) := by
  obtain ⟨ρ,hρ,hcρ,hcore,heq⟩ := coloring_profile_integer_radius t c (by omega) hc
  refine ⟨ρ,hρ,hcρ,hcore,heq,?_⟩
  intro q F hcard hs hcov G P
  classical
  have hzero (z : ℝ) (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
      (h : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
      {W : Finset (Fin q) → ℝ} (hem : W ∅ = 1)
      (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id)) :=
    let cc := coloring_profile_row_cutoff t c ht hc z hz hcz h
    show W Finset.univ ≤ 0 ↔ (W Finset.univ = 0 ∧ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * z = (1 - ((c : ℝ) - K.card) * z) ^ t) from by
      obtain ⟨k,g,b,e,hk,hkt,hg,he,he',hb,hfull,hmiss,hslope,hkr,hstart⟩ := cc
      exact coloring_profile_row_zero hs hcard hcov hem recW hk hkt hc hz hg he he' hb
        hfull hmiss hslope hcz hkr hstart h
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
    obtain ⟨_,K,_,hK,he⟩ := (hzero z hz hcz (fun x hx => (hsmall x hx).le) hem recW).mp hbad
    exact (hsmall _ hK).ne he
  · obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F ρ
    change (graph_indep_poly (coloring_profile_covered_graph F)).eval (-ρ) = 0 ↔ _
    rw [← hw]
    refine ⟨fun h => ((hzero ρ hρ hcρ hcore hem recW).mp h.le).2,?_⟩
    rintro ⟨K,hK,_,he⟩
    rw [ColoringLong.of_sun hs hcard hcov hem recW K hK, ← he, sub_self]
