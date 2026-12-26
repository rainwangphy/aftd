import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsAffordableCutPacking
import AFTD.Kb.GameTheoryEconomics.AnyPriceShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_aps_linear

Topic: fair_division   Node: 44f2d0654699

Provenance: original. Related work: OP-4106, IN-2760. See state/campaigns/subadditive_half_mms/retry.md. Adapt the one-class guarantee of Lemma 2, https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf, with two possible draws on each spent bid in place of fixed-length trials. The knowledge base defines the benchmark using all real price vectors. Only its upper bound at nonnegative vectors is used here.

For all natural numbers n, m, d with n positive and d > 42 n, every profile v of n normalized monotone subadditive real valuations on subsets of m goods admits a complete allocation giving each agent at least half of their AnyPrice share at entitlement 1/d.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 2200

theorem subadditive_half_aps_linear (n m d : ℕ) (hn : 0 < n) (hd : 42*n < d)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * any_price_share (v i) (1 / (d:ℝ)) ≤ v i (bundle_of σ i) := by
  classical
  let W (i : Fin n) (S : Finset (Fin m)) := (1 / 2 : ℝ) * any_price_share (v i) (1 / (d:ℝ)) ≤ v i S
  have cheap (i) (p : Fin m → ℝ) (p0 : ∀ e, 0 ≤ p e) : ∃ C : Finset (Fin m),
      (d:ℝ) * (∑ e ∈ C, p e) ≤ ∑ e, p e ∧ ∀ S, W i (C ∩ S) ∨ W i (C \ S) := by
    let Y (q : Fin m → ℝ) := {C : Finset (Fin m) // ∑ e ∈ C, q e ≤ 1 / (d:ℝ) * ∑ e, q e}
    let f (q : Fin m → ℝ) := ⨆ C : Y q, v i C
    have dn : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have : Nonempty (Y p) := ⟨⟨∅, by simp only [Finset.sum_empty]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => p0 e)⟩⟩
    have bd : BddBelow (Set.range f) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q,rfl⟩
      unfold f
      apply Real.iSup_nonneg
      exact fun C => (hv i).2.1.1.trans ((hv i).2.1.2 _ _ (Finset.empty_subset _))
    obtain ⟨C,h⟩ := exists_eq_ciSup_of_finite (f:=fun C : Y p => v i C)
    have hC : any_price_share (v i) (1 / (d:ℝ)) ≤ v i C := (ciInf_le bd p).trans h.symm.le
    refine ⟨C,?_,fun S => ?_⟩
    · have h := C.property
      simp only [one_div,inv_mul_eq_div] at h
      rw [mul_comm]
      exact (le_div_iff₀ dn).mp h
    have hh := (hv i).2.2 (C.val ∩ S) (C.val \ S)
    rw [show C.val ∩ S ∪ (C.val \ S) = C.val by ext; simp; tauto] at hh
    unfold W
    by_contra! no
    linarith [no.1,no.2]
  obtain ⟨S,hS,disj⟩ := mms_affordable_cut_packing hn hd (W:=W)
    (fun i A B hAB hA => LE.le.trans hA ((hv i).2.1.2 _ _ hAB)) cheap
  let σ : Fin m → Fin n := fun e => if h : ∃ i, e ∈ S i then h.choose else ⟨0, hn⟩
  refine ⟨σ, fun i => LE.le.trans (hS i) ((hv i).2.1.2 _ _ fun e he => ?_)⟩
  have h : ∃ i, e ∈ S i := ⟨i, he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [σ, dif_pos h]
  by_contra ne
  exact Finset.disjoint_left.mp (disj ne) h.choose_spec he
