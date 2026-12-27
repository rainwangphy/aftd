import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceVariableCostSchedule
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# half_bundle_lottery_of_deadline_selection

Topic: fair_division   Node: 4f1c41e297c4

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For monotone valuations and prescribed request distributions with item bounds b, suppose there are common nonnegative costs and thresholds k such that each supported request of agent i can lose any goods of total cost strictly below k(i) and still earn half its value from a surviving subset costing at most k(i). If for every nonnegative bid vector a choice of targets pays six sevenths of expected bids and meets the recursive start deadlines of HalfDue.selection, then there is a conditional lottery at rate six sevenths.
-/

noncomputable section
namespace HalfDue
open Finset HalfMenus
set_option maxHeartbeats 1600000

variable {n m : ℕ}

def demand (p u : Price m) (z : ℝ) := ∑ S, if z ≤ u S then p S else 0
def feasible (R : Finset (Fin n)) (b k z : Fin n → ℝ) (p u : Fin n → Price m) :=
  (∀ i ∈ R, 0 < demand (p i) (u i) (z i)) ∧
  ∀ Q ⊆ R, Q.Nonempty → ∃ i ∈ Q,
    (∑ j ∈ Q.erase i, k j) < k i ∨
    (∑ j ∈ Q.erase i, k j) * b i < k i * demand (p i) (u i) (z i)

def selection (b k : Fin n → ℝ) (p : Fin n → Price m) :=
  ∀ u : Fin n → Price m, (∀ i S, 0 ≤ u i S) →
    ∃ R : Finset (Fin n), ∃ z : Fin n → ℝ, feasible R b k z p u ∧
      6/7 * (∑ i, ∑ S, u i S * p i S) ≤ ∑ i ∈ R, z i

lemma serve (b k z : Fin n → ℝ) (p u f : Fin n → Price m) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, p i ∈ Lottery ℝ (Bundle m))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (win : ∀ i S T, 0 < p i S → z i ≤ u i S → T ⊆ S → (∑ e ∈ T, w e) < k i →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ z i ≤ f i A)
    (R : Finset (Fin n)) (hr : feasible R b k z p u) :
    ∃ X : Fin n → Bundle m, (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i ∈ R, (∑ e ∈ X i, w e) ≤ k i ∧ z i ≤ f i (X i)) ∧
      ∀ i ∉ R, X i = ∅ := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with he|hne
    · exact ⟨fun _ => ∅, by simp [he]⟩
    obtain ⟨i,hi,hd⟩ := hr.2 R (Subset.refl _) hne
    have sub := erase_subset i R
    have hold : feasible (R.erase i) b k z p u :=
      ⟨fun j hj => hr.1 j (sub hj),fun Q hQ => hr.2 Q (hQ.trans sub)⟩
    obtain ⟨X,hdis,hX,hout⟩ := ih (R.erase i) (erase_ssubset hi) hold
    let U := (R.erase i).biUnion X
    have hU : (∑ e ∈ U, w e) ≤ ∑ j ∈ R.erase i, k j := by
      unfold U
      rw [sum_biUnion (fun j _ l _ hne' => hdis j l hne')]
      exact sum_le_sum fun j hj => (hX j hj).1
    let x := demand (p i) (u i) (z i)
    have hx : 0 < x := hr.1 i hi
    let h := if (∑ j ∈ R.erase i, k j) < k i then 1 else b i / x
    have h1 : h = 1 ∨ b i ≤ h*x := by
      unfold h
      split
      · exact Or.inl rfl
      right
      rw [div_mul_cancel₀ _ hx.ne']
    have h2 : (∑ e ∈ U, w e) * h < k i := by
      unfold h
      split
      · rename_i ht
        rw [mul_one]
        exact hU.trans_lt ht
      rename_i ht
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hx).mpr ((mul_le_mul_of_nonneg_right hU (hb i)).trans_lt
        (hd.resolve_left ht))
    obtain ⟨A,hAU,hAc,hAz⟩ := HalfVariableSlots.offer (b i) (k i) (z i) h w (p i)
      (f i) (u i) hw (hp i).1 (hl i) hx h1 (win i) U h2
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
end HalfDue
end
open Finset HalfMenus
set_option maxHeartbeats 1600000

theorem half_bundle_lottery_of_deadline_selection
    {n m : ℕ} (b k : Fin n → ℝ) (v p : Fin n → Price m) (w : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hv : ∀ i, is_monotone_valuation (v i))
    (hp : ∀ i, p i ∈ Lottery ℝ (Bundle m))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (hw : ∀ e, 0 ≤ w e)
    (win : ∀ i S T, 0 < p i S → T ⊆ S → (∑ e ∈ T, w e) < k i →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ v i S ≤ 2 * v i A)
    (sel : HalfDue.selection b k p) :
    half_bundle_lottery v p (6/7) := by
  classical
  refine HalfMenus.access v p hv hp _ (by norm_num) (by norm_num) ?_
  intro r
  let u i := uplift (v i) (p i) (r i)
  let f i := gain (v i) (r i)
  have hn (i S) : 0 ≤ u i S := by
    unfold u uplift
    split
    · exact le_max_right _ _
    exact le_rfl
  obtain ⟨R,z,hr,hs⟩ := sel u hn
  have ok (i S T) (hS : 0 < p i S) (hz : z i ≤ u i S)
      (hT : T ⊆ S) (ht : (∑ e ∈ T, w e) < k i) :
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ z i ≤ f i A := by
    obtain ⟨A,ha,hd,ht',he⟩ := win i S T hS hT ht
    refine ⟨A,ha,hd,ht',hz.trans ?_⟩
    have hh := HalfMenus.paid (v i) (r i) A S (by rw [inter_eq_right.mpr ha]; exact he)
    unfold u uplift
    rw [if_pos hS]
    exact max_le (sub_le_sub hh (le_refl (reward (v i) (r i) ∅))) (gain_nn (hv i) (r i) A)
  obtain ⟨X,hD,hX,_⟩ := HalfDue.serve b k z p u f w hw hb hp hl ok R hr
  refine ⟨X,hD,hs.trans ?_⟩
  exact (sum_le_sum (fun i hi => (hX i hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => gain_nn (hv i) _ _))
