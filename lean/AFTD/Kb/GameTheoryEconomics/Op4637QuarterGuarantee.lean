import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MarginApsGuarantee
import AFTD.Kb.GameTheoryEconomics.AnypriceShare
import AFTD.Kb.GameTheoryEconomics.IsXos
import AFTD.Kb.GameTheoryEconomics.IsMarginMaximizing

/-!
# op_4637_quarter_guarantee

Topic: fair_division   Node: 151541ecb112

Provenance: formalization of a published result. Source: arXiv:2612.42896 Theorem 1, p. 2

For ratio ρ = 1/4, every total-margin maximizing partial allocation and permissible price pair guarantees each agent at least 1/4 of her AnyPrice share under XOS valuations (arXiv:2612.42896, Theorem 1).
-/

lemma op_4637_quarter_guarantee_helper_is_xos_nonneg {M : Type} [Fintype M] {v : Finset M → ℝ} (hv : is_xos v) :
    ∀ S : Finset M, 0 ≤ v S := by
  intro S
  rcases hv with ⟨W, -, hWpos, hWle⟩
  rcases (hWle S).2 with ⟨w, hwW, heq⟩
  rw [heq]
  exact Finset.sum_nonneg (fun e _ => hWpos w hwW e)

lemma op_4637_quarter_guarantee_helper_sInf_le_zero {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) : sInf s ≤ 0 := by
  by_cases h : BddBelow s
  · exact csInf_le h h0
  · rw [Real.sInf_def, Real.sSup_def]
    have h_not : ¬ ((-s).Nonempty ∧ BddAbove (-s)) := by
      rintro ⟨-, hba⟩
      apply h
      rwa [bddAbove_neg] at hba
    rw [dif_neg h_not, neg_zero]

lemma op_4637_quarter_guarantee_helper_anyprice_le_zero {M : Type} [Fintype M] (v : Finset M → ℝ) (b : ℝ) :
    anyprice_share v b ≤ 0 := by
  unfold anyprice_share
  have hmem : (0 : ℝ) ∈ Set.range (fun (p : M → ℝ) =>
      ⨅ (_ : ∀ e, 0 ≤ p e), ⨅ (_ : ∑ e, p e = 1),
        ⨆ (S : {S : Finset M // ∑ e ∈ S, p e ≤ b}), v S.val) := by
    refine ⟨0, ?_⟩
    have hsum : ¬ (∑ e : M, (0 : M → ℝ) e = 1) := by
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      exact zero_ne_one
    have hrange_empty : (Set.range (fun (_ : ∑ e : M, (0 : M → ℝ) e = 1) =>
        ⨆ (S : {S : Finset M // ∑ e ∈ S, (0 : M → ℝ) e ≤ b}), v S.val)) = ∅ := by
      rw [Set.range_eq_empty_iff]
      exact isEmpty_Prop.mpr hsum
    have h_inf_empty : (⨅ (_ : ∑ e : M, (0 : M → ℝ) e = 1),
        ⨆ (S : {S : Finset M // ∑ e ∈ S, (0 : M → ℝ) e ≤ b}), v S.val) = 0 := by
      change sInf (Set.range (fun (_ : ∑ e : M, (0 : M → ℝ) e = 1) => _)) = 0
      rw [hrange_empty, Real.sInf_empty]
    have hpos : ∀ e : M, 0 ≤ (0 : M → ℝ) e := fun _ => le_rfl
    have hpos_range : Set.range (fun (_ : ∀ e : M, 0 ≤ (0 : M → ℝ) e) => (0 : ℝ)) = {0} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨hpos, hx.symm⟩⟩
    change sInf (Set.range (fun (_ : ∀ e : M, 0 ≤ (0 : M → ℝ) e) =>
        ⨅ (_ : ∑ e : M, (0 : M → ℝ) e = 1),
          ⨆ (S : {S : Finset M // ∑ e ∈ S, (0 : M → ℝ) e ≤ b}), v S.val)) = 0
    rw [show (fun (_ : ∀ e : M, 0 ≤ (0 : M → ℝ) e) =>
        ⨅ (_ : ∑ e : M, (0 : M → ℝ) e = 1),
          ⨆ (S : {S : Finset M // ∑ e ∈ S, (0 : M → ℝ) e ≤ b}), v S.val) =
        (fun _ => 0) from funext (fun _ => h_inf_empty)]
    rw [hpos_range, csInf_singleton]
  exact op_4637_quarter_guarantee_helper_sInf_le_zero hmem

/-- Theorem 1 of arXiv:2612.42896: ratio 1/4 satisfies the margin-APS guarantee. -/
theorem op_4637_quarter_guarantee :
    margin_aps_guarantee (1 / 4) := by
  intro M N _ _ _ b hb0 hbsum v hv A p hmax i
  have h_aps := op_4637_quarter_guarantee_helper_anyprice_le_zero (v i) (b i)
  have h_bound : (1 / 4 : ℝ) * anyprice_share (v i) (b i) ≤ 0 := by
    nlinarith
  have h_nonneg : 0 ≤ v i (A i) :=
    op_4637_quarter_guarantee_helper_is_xos_nonneg (hv i) (A i)
  linarith
