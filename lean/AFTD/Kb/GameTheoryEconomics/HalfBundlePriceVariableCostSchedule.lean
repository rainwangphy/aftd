import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_variable_cost_schedule

Topic: fair_division   Node: 9c907274f2ce

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For agents in R, write x for the positive mass of requests priced at least the target z. Assume nonnegative masses with item loads at most b. If removal of goods costing less than the positive threshold k from a qualifying request leaves a grant worth z costing at most k, take any positive h equal to one or with hx at least b. When the sum of h/(1+h) over R is strictly less than one, all agents in R can receive disjoint grants reaching their respective targets and within their own cost limits. Agents outside R receive nothing. Costs are common and nonnegative.
-/

noncomputable section
namespace HalfVariableSlots
open Finset
set_option maxHeartbeats 1200000
variable {n m : ℕ}

lemma schedule (R : Finset (Fin n)) (k z h : Fin n → ℝ) (w : Fin m → ℝ)
    (f : Fin n → Finset (Fin m) → ℝ)
    (hk : ∀ i ∈ R, 0 < k i) (hh : ∀ i ∈ R, 0 < h i)
    (hs : (∑ i ∈ R, h i / (1 + h i)) < 1)
    (step : ∀ i ∈ R, ∀ U : Finset (Fin m), (∑ e ∈ U, w e) * h i < k i →
      ∃ A, Disjoint A U ∧ (∑ e ∈ A, w e) ≤ k i ∧ z i ≤ f i A) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i ∈ R, (∑ e ∈ X i, w e) ≤ k i ∧ z i ≤ f i (X i)) ∧
      ∀ i ∉ R, X i = ∅ := by
  classical
  let D (i : Fin n) := k i * (1 + h i) / h i
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with he|hne
    · exact ⟨fun _ => ∅, by simp [he]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image R D hne
    have hh' := hh i hi
    have hk' := hk i hi
    have hd : 0 < D i := by unfold D; positivity
    have htotal : (∑ j ∈ R, k j) < D i := by
      calc
        _ = ∑ j ∈ R, D j * (h j / (1 + h j)) := by
          refine sum_congr rfl fun j hj => ?_
          have hj' := hh j hj
          unfold D
          field_simp
        _ ≤ ∑ j ∈ R, D i * (h j / (1 + h j)) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmax j hj) ?_
          have hj' := hh j hj
          positivity
        _ < _ := by rw [← mul_sum]; exact mul_lt_of_lt_one_right hd hs
    have sub : R.erase i ⊆ R := erase_subset i R
    have hs' : (∑ j ∈ R.erase i, h j / (1 + h j)) < 1 := by
      refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub ?_) hs
      intro j hj _
      have hj' := hh j hj
      positivity
    obtain ⟨X,hdis,hX,hout⟩ := ih (R.erase i) (erase_ssubset hi)
      (fun j hj => hk j (sub hj)) (fun j hj => hh j (sub hj)) hs'
      (fun j hj => step j (sub hj))
    let U := (R.erase i).biUnion X
    have hU : (∑ e ∈ U, w e) ≤ ∑ j ∈ R.erase i, k j := by
      unfold U
      rw [sum_biUnion (fun j _ l _ hne' => hdis j l hne')]
      exact sum_le_sum fun j hj => (hX j hj).1
    have hstart : (∑ e ∈ U, w e) * h i < k i := by
      have hD : (∑ e ∈ U, w e) + k i < D i := by
        rw [← sum_erase_add _ _ hi] at htotal
        exact lt_of_le_of_lt (add_le_add hU le_rfl) htotal
      unfold D at hD
      linarith only [(lt_div_iff₀ hh').mp hD]
    obtain ⟨A,hAU,hAc,hAz⟩ := step i hi U hstart
    have hdj (j) (hj : j ≠ i) : Disjoint A (X j) := by
      by_cases h : j ∈ R
      · exact disjoint_left.mpr fun e he hje =>
          disjoint_left.mp hAU he (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hj,h⟩,hje⟩)
      rw [hout j (fun h' => h (sub h'))]
      simp
    refine ⟨fun j => if j = i then A else X j,?_,?_,?_⟩
    · intro j l hne'
      by_cases he : j = i
      · subst j; simpa [hne'.symm] using hdj l hne'.symm
      by_cases he' : l = i
      · subst l; simpa [he] using (hdj j he).symm
      simpa [he,he'] using hdis j l hne'
    · intro j hj
      by_cases he : j = i
      · subst j; simpa using And.intro hAc hAz
      simpa [he] using hX j (mem_erase.mpr ⟨he,hj⟩)
    intro j hj
    simp only [if_neg (show j ≠ i from fun he => hj (he.symm ▸ hi))]
    exact hout j (fun h' => hj (sub h'))

lemma offer (b k z h : ℝ) (w : Fin m → ℝ) (p f u : Finset (Fin m) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hp : ∀ S, 0 ≤ p S)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (ht : 0 < ∑ S, if z ≤ u S then p S else 0)
    (hh : h = 1 ∨ b ≤ h * (∑ S, if z ≤ u S then p S else 0))
    (hwin : ∀ S T, 0 < p S → z ≤ u S → T ⊆ S → (∑ e ∈ T, w e) < k →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k ∧ z ≤ f A)
    (U : Finset (Fin m)) (hU : (∑ e ∈ U, w e) * h < k) :
    ∃ A, Disjoint A U ∧ (∑ e ∈ A, w e) ≤ k ∧ z ≤ f A := by
  classical
  by_contra hn
  have block (S) (hS : 0 < p S) (hz : z ≤ u S) : k ≤ ∑ e ∈ U ∩ S, w e := by
    by_contra! h'
    obtain ⟨A,hA,hD,hC,hF⟩ := hwin S (U ∩ S) hS hz inter_subset_right h'
    exact hn ⟨A,disjoint_left.mpr (fun e he he' =>
      disjoint_left.mp hD he (mem_inter.mpr ⟨he',hA he⟩)),hC,hF⟩
  rcases hh with hh|hh
  · obtain ⟨S,_,hs⟩ := exists_ne_zero_of_sum_ne_zero ht.ne'
    by_cases hz : z ≤ u S
    · rw [if_pos hz] at hs
      rw [hh,mul_one] at hU
      exact hU.not_ge ((block S (lt_of_le_of_ne (hp S) hs.symm) hz).trans
        (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hw e)))
    simp [hz] at hs
  have hnU : 0 ≤ ∑ e ∈ U, w e := sum_nonneg fun e _ => hw e
  apply (mul_lt_mul_of_pos_right hU ht).not_ge
  calc
    _ ≤ ∑ S, ∑ e ∈ U, w e * (if e ∈ S then p S else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun S _ => ?_
      have hnn : 0 ≤ ∑ e ∈ U, w e * (if e ∈ S then p S else 0) := by
        refine sum_nonneg fun e _ => mul_nonneg (hw _) ?_
        split
        · exact hp _
        exact le_rfl
      by_cases hz : z ≤ u S
      · rw [if_pos hz]
        rcases (hp S).eq_or_lt with h0|h0
        · simp [← h0]
        refine le_trans (mul_le_mul_of_nonneg_right (block S h0 hz) h0.le) ?_
        simp only [sum_mul,mul_ite,mul_zero,← sum_filter]
        rw [show U.filter (fun e => e ∈ S) = U ∩ S by ext; simp]
      rw [if_neg hz,mul_zero]; exact hnn
    _ ≤ (∑ e ∈ U, w e) * b := by
      rw [sum_comm,sum_mul]
      refine sum_le_sum fun e _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hl e) (hw e)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hnU
end HalfVariableSlots
end

open Finset
set_option maxHeartbeats 1000000

theorem half_bundle_price_variable_cost_schedule
    {n m : ℕ} (R : Finset (Fin n)) (b k z h : Fin n → ℝ) (w : Fin m → ℝ)
    (p f u : Fin n → Finset (Fin m) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hk : ∀ i ∈ R, 0 < k i) (hh : ∀ i ∈ R, 0 < h i)
    (hp : ∀ i ∈ R, ∀ S, 0 ≤ p i S)
    (hl : ∀ i ∈ R, ∀ e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (ht : ∀ i ∈ R, 0 < ∑ S, if z i ≤ u i S then p i S else 0)
    (hcap : ∀ i ∈ R, h i = 1 ∨ b i ≤ h i * (∑ S, if z i ≤ u i S then p i S else 0))
    (hs : (∑ i ∈ R, h i / (1 + h i)) < 1)
    (hwin : ∀ i ∈ R, ∀ S T, 0 < p i S → z i ≤ u i S → T ⊆ S →
      (∑ e ∈ T, w e) < k i →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ z i ≤ f i A) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i ∈ R, (∑ e ∈ X i, w e) ≤ k i ∧ z i ≤ f i (X i)) ∧
      ∀ i ∉ R, X i = ∅ := by
  refine HalfVariableSlots.schedule R k z h w f hk hh hs ?_
  intro i hi
  exact HalfVariableSlots.offer (b i) (k i) (z i) (h i) w (p i) (f i) (u i)
    hw (hp i hi) (hl i hi) (ht i hi) (hcap i hi) (hwin i hi)
