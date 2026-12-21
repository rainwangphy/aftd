import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileBudgetPositive
import AFTD.Kb.Tcs.ColoringProfileAllCommonOrPrivate
import AFTD.Kb.Tcs.ColoringProfileLargeZero
import AFTD.Kb.Tcs.ColoringProfileIntegerRadius
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_uniform_sunflower_optimal_of_budget

Topic: information   Node: 404557822745

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Fix t,c ≥ 2. Assume the following bound for every family of t distinct c-element rows covering any finite alphabet and every z > 0 satisfying cz < 1 and all integer-core tests. If some letter occurs in at least two but fewer than t rows, write L for all letters appearing in at least two rows. For x in L let p(x) be z divided by the product over incident rows I of (1−z times the number of letters of I outside L), and D(x) be the sum of p(y) for y in L sharing no row with x. Assume Σ p(x)φ(D(x)) over x in L is less than one, where φ(d)=(1−exp(−d))/d for d ≠ 0 and φ(0)=1. Then the following holds. There exists a real ρ > 0 with cρ < 1 such that every natural x < c satisfies xρ ≤ (1 − (c−x)ρ)^t and at least one gives equality. For that same ρ, for every natural q and family F of t distinct c-element subsets covering Fin q, the independence polynomial P of the graph joining distinct symbols in a common row satisfies P(−z)>0 for every real 0 ≤ z < ρ. Also P(−ρ)=0 if and only if F is a sunflower with a common core of size x < c satisfying xρ = (1 − (c−x)ρ)^t. All numerical factors in the inequalities are real.
-/

theorem coloring_profile_uniform_sunflower_optimal_of_budget
    (t c : ℕ) (ht : 2 ≤ t) (hc : 2 ≤ c)
    (hb : ∀ {q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ},
      (∀ I ∈ F, I.card = c) → F.card = t → F.biUnion id = Finset.univ →
      0 < z → c*z < 1 →
      (∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) →
      (∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) →
      let B (x : Fin q) := F.filter (fun I => x ∈ I)
      let L := Finset.univ.filter (fun x => 2 ≤ (B x).card)
      let S := Finset.univ \ L
      let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
      (∑ x ∈ L, p x * (let d := ∑ y ∈ L \ (B x).biUnion id, p y
                       if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1) :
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
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
      (hbad : W Finset.univ ≤ 0) :
      ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * z = (1 - ((c : ℝ) - K.card) * z) ^ t := by
    have hn : ¬∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t := by
      intro hx
      exact hbad.not_gt (coloring_profile_budget_positive hs hcov hz hcz hem recW
        (hb hs hcard hcov hz hcz h hx))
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
    obtain ⟨K,_,hK,he⟩ := hzero z hz hcz (fun x hx => (hsmall x hx).le) hem recW hbad
    exact (hsmall _ hK).ne he
  · obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F ρ
    change (graph_indep_poly (coloring_profile_covered_graph F)).eval (-ρ) = 0 ↔ _
    rw [← hw]
    refine ⟨fun h => hzero ρ hρ hcρ hcore hem recW h.le,?_⟩
    rintro ⟨K,hK,_,he⟩
    rw [ColoringLong.of_sun hs hcard hcov hem recW K hK, ← he, sub_self]
