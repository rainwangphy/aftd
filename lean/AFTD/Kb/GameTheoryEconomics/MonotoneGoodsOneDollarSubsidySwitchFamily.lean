import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy

/-!
# monotone_goods_one_dollar_subsidy_switch_family

Topic: fair_division   Node: 0d142c20d885

Provenance: helper lemma. OP-4525, IN-2862. Generalization of the one-short minimization argument to a family closed under selected transfers.

Consider real bundle valuations and any distinguished agent z. Every other agent has marginal increases of at most one. Suppose a nonempty family of states consists of complete allocations each with a designated label a. For every state and every pair of labels b,c where some agent other than z values b more than one above c, every agent other than z must value a at most as highly as c, and there must be a good one can move from b to a to obtain another state with designated label b. Then there exists a complete allocation with envy-eliminating nonnegative subsidies at most one per agent.
-/

set_option maxHeartbeats 1300000
namespace SubsidySwitch
open Finset
variable {m n : ℕ}
noncomputable def score (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (σ : Fin m → Fin n) (π : Equiv.Perm (Fin n)) :=
  ∑ i, if i = z then 0 else v i (bundle_of σ (π i))

lemma compare {v : Fin n → Finset (Fin m) → ℝ} {z : Fin n}
    {σ : Fin m → Fin n} {c : Fin n} (b : Fin n) (π : Equiv.Perm (Fin n)) (hπ : π z = c)
    (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ i, i ≠ z → v i (bundle_of σ b) ≤ v i (bundle_of σ c) + d) :
    ∃ ρ : Equiv.Perm (Fin n), ρ z = b ∧ score v z σ π ≤ score v z σ ρ + d := by
  refine ⟨π.trans (Equiv.swap c b), by simp [hπ], ?_⟩
  have tot : (∑ i, if π i = b then d else 0) = d := by
    rw [Equiv.sum_comp π (fun j => if j = b then d else 0)]
    simp
  unfold score
  conv_rhs => rhs; rw [← tot]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = z
  · simp only [if_pos hi, zero_add]
    split <;> linarith only [hd]
  rw [if_neg hi,if_neg hi,Equiv.trans_apply]
  by_cases hb : π i = b
  · rw [if_pos hb,hb,Equiv.swap_apply_right]
    exact h i hi
  have ne : π i ≠ c := by rw [← hπ]; exact π.injective.ne hi
  rw [Equiv.swap_apply_of_ne_of_ne ne hb,if_neg hb,add_zero]

lemma move {v : Fin n → Finset (Fin m) → ℝ} {z : Fin n}
    (hv : ∀ i, i ≠ z → ∀ (S : Finset (Fin m)) e, v i (insert e S) - v i S ≤ 1)
    {σ : Fin m → Fin n} {a b : Fin n} {e : Fin m} (he : σ e = b)
    (π : Equiv.Perm (Fin n)) (hp : π z = b) :
    score v z (Function.update σ e a) π ≤ score v z σ π + 1 := by
  have aa : bundle_of (Function.update σ e a) a = insert e (bundle_of σ a) := by
    ext x
    by_cases h : x = e <;> simp [bundle_of,h]
  have rest (j : Fin n) (hjb : j ≠ b) (hja : j ≠ a) :
      bundle_of (Function.update σ e a) j = bundle_of σ j := by
    ext x
    by_cases h : x = e <;> simp [bundle_of,h,hjb.symm,hja.symm,he]
  have tot : (∑ i, if π i = a then (1:ℝ) else 0) = 1 := by
    rw [Equiv.sum_comp π (fun i => if i = a then (1:ℝ) else 0)]
    simp
  unfold score
  conv_rhs => rhs; rw [← tot]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = z
  · simp only [if_pos hi, zero_add]
    split <;> norm_num
  rw [if_neg hi,if_neg hi]
  have hne : π i ≠ b := by rw [← hp]; exact π.injective.ne hi
  by_cases ha : π i = a
  · rw [if_pos ha,ha,aa]
    linarith only [hv i hi (bundle_of σ a) e]
  rw [if_neg ha,rest _ hne ha,add_zero]
end SubsidySwitch

theorem monotone_goods_one_dollar_subsidy_switch_family {m n : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (hv : ∀ i, i ≠ z → ∀ (S : Finset (Fin m)) e, v i (insert e S) - v i S ≤ 1)
    (P : (Fin m → Fin n) → Fin n → Prop)
    (start : ∃ σ a, P σ a)
    (step : ∀ σ a, P σ a → ∀ b c,
      (∃ i, i ≠ z ∧ v i (bundle_of σ c) + 1 < v i (bundle_of σ b)) →
      (∀ i, i ≠ z → v i (bundle_of σ a) ≤ v i (bundle_of σ c)) ∧
      ∃ e, σ e = b ∧ P (Function.update σ e a) b) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  classical
  let F := SubsidySwitch.score v z
  let T (a : Fin n) := Finset.univ.filter fun π : Equiv.Perm (Fin n) => π z = a
  have init (a : Fin n) : (T a).Nonempty :=
    ⟨Equiv.swap z a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.swap_apply_left _ _⟩⟩
  choose best belongs best_le using fun σ a =>
    Finset.exists_max_image (T a) (F σ) (init a)
  let S := Finset.univ.filter fun q : (Fin m → Fin n) × Fin n => P q.1 q.2
  obtain ⟨σ₀,a₀,h₀⟩ := start
  obtain ⟨⟨σ,a⟩,hσ,hmin⟩ := Finset.exists_min_image S
    (fun q => F q.1 (best q.1 q.2)) ⟨(σ₀,a₀),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩⟩
  apply subsidy_of_fixed_row_deletions v σ z 1
  intro c b π hπ
  by_cases risk : ∃ i, i ≠ z ∧ v i (bundle_of σ c) + 1 < v i (bundle_of σ b)
  · obtain ⟨le,e,he,hnext⟩ := step σ a (Finset.mem_filter.mp hσ).2 b c risk
    obtain ⟨ρ,hρ,hr⟩ := SubsidySwitch.compare (v := v) (σ := σ) a π hπ 0 le_rfl
      (fun i hi => by simpa using le i hi)
    rw [add_zero] at hr
    let τ := Function.update σ e a
    have top := best_le σ a ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hρ⟩)
    have low : F σ (best σ a) ≤ F τ (best τ b) :=
      hmin (τ,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnext⟩)
    have hb := (Finset.mem_filter.mp (belongs τ b)).2
    exact ⟨best τ b,hb,((hr.trans top).trans low).trans
      (SubsidySwitch.move (a := a) hv he _ hb)⟩
  · exact SubsidySwitch.compare (v := v) (σ := σ) b π hπ 1 zero_le_one
      (fun i hi => le_of_not_gt fun h => risk ⟨i,hi,h⟩)
