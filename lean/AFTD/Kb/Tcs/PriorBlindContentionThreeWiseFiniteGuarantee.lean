import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindUniformContentionValueBounds
import AFTD.Kb.Tcs.UniformCapacitySelectorRows
import AFTD.Kb.Tcs.UniformCapacitySelectorMarginal
import AFTD.Kb.Tcs.ThreeWiseActiveConditionalCountVariance
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee
import AFTD.Kb.Tcs.UniformCapacitySelectorWeight

/-!
# prior_blind_contention_three_wise_finite_guarantee

Topic: online_algorithms   Node: d13256ff2b9e

Provenance: original. Related work: OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

For every integer capacity k at least one and every integer independence order t at least three, the prior-blind uniform contention value at (t,k) is at least 1−(sqrt(k)/2+1)/k.
-/

open Finset

private theorem truncation_centered_loss_bound {Ω : Type*} [Fintype Ω]
    (ν Y : Ω → ℝ) (m s : ℝ) (hn : ∀ o,0≤ ν o) (hs : 0<s)
    (h₀ : (∑ o,ν o)=1) (h₁ : (∑ o,ν o*Y o)=m)
    (h₂ : (∑ o,ν o*(Y o-m)^2)≤ s^2) :
    (∑ o,ν o*max (Y o-m) 0)≤ s/2 := by
  have center : (∑ o,ν o*(Y o-m))=0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h₀,h₁]; ring
  have point (z : ℝ) : 4*s*max z 0≤ z^2+2*s*z+s^2 := by
    by_cases h : 0≤ z
    · rw [max_eq_left h]; nlinarith only [sq_nonneg (z-s)]
    · rw [max_eq_right (le_of_not_ge h)]; nlinarith only [sq_nonneg (z+s)]
  have row (o : Ω) : (4*s)*(ν o*max (Y o-m) 0)≤
      ν o*(Y o-m)^2+(2*s)*(ν o*(Y o-m))+s^2*ν o := by
    linarith only [mul_le_mul_of_nonneg_left (point (Y o-m)) (hn o)]
  have e := sum_le_sum (s:=univ) (fun o _ => row o)
  simp only [sum_add_distrib,← mul_sum,center,h₀] at e
  by_contra! h
  nlinarith only [e,h₂,mul_pos hs (sub_pos.mpr h)]

theorem prior_blind_contention_three_wise_finite_guarantee (t k : ℕ) (ht : 3≤ t) (hk : 1≤ k) :
    1-(Real.sqrt (k:ℝ)/2+1)/(k:ℝ)≤ prior_blind_uniform_contention_value t k := by
  classical
  let s := Real.sqrt (k:ℝ)
  let c := 1-(s/2+1)/(k:ℝ)
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hs : 0<s := Real.sqrt_pos.2 hkR
  have hsq : s^2=(k:ℝ) := Real.sq_sqrt hkR.le
  by_cases hc : c≤ 0
  · exact hc.trans (prior_blind_uniform_contention_value_bounds t k).1
  have feasible : prior_blind_contention_guarantee t k c := by
    intro n _ x hx htotal
    obtain ⟨σpos,σnorm,σcap⟩ := uniform_capacity_selector_rows (V:=Fin n) k
    refine ⟨uniform_capacity_selector_weight k,σpos,σnorm,σcap,?_⟩
    intro μ hμ _ hI i hi
    let ν := fun R : Finset (Fin n) => if i∈R then μ R/x i else 0
    let Y := fun R : Finset (Fin n) => ((R.erase i).card:ℝ)
    let m := ∑ j∈univ.erase i,x j
    let f := fun R : Finset (Fin n) => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i∈S),uniform_capacity_selector_weight k R S
    have hn (R) : 0≤ ν R := by
      dsimp only [ν]; split_ifs
      · exact div_nonneg (hμ R) hi.le
      · exact le_rfl
    have hf (R) : 0≤ f R := sum_nonneg (fun S _ => σpos R S)
    have hm : m≤ (k:ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (f:=x) (subset_univ _) (fun j _ _ => (hx j).1)).trans htotal
    obtain ⟨h₀,h₁,h₂⟩ := three_wise_active_conditional_count_variance x μ i hi (fun J h => hI J (h.trans (ht.trans (le_max_right 1 t))))
    change (∑ R,ν R)=1 at h₀
    change (∑ R,ν R*Y R)=m at h₁
    change (∑ R,ν R*(Y R-m)^2)≤ m at h₂
    have centered := truncation_centered_loss_bound ν Y m s hn hs h₀ h₁ (h₂.trans (hsq ▸ hm))
    have point (R : Finset (Fin n)) (hit : i∈R) : 1-f R≤ (max (Y R-m) 0+1)/(k:ℝ) := by
      have Rpos : (0:ℝ)<R.card := by exact_mod_cast card_pos.mpr ⟨i,hit⟩
      have hY : Y R+1=R.card := by
        dsimp only [Y]; exact_mod_cast card_erase_add_one hit
      change 1-(∑ S ∈ univ.filter (fun S : Finset (Fin n) => i∈S),uniform_capacity_selector_weight k R S)≤ _
      rw [uniform_capacity_selector_marginal k hk R i hit]
      by_cases h : R.card≤ k
      · rw [min_eq_right h,div_self Rpos.ne',sub_self]
        exact div_nonneg (by linarith only [le_max_right (Y R-m) 0]) hkR.le
      · have h' : k≤ R.card := le_of_not_ge h
        have hR : (k:ℝ)≤ R.card := by exact_mod_cast h'
        rw [min_eq_left h']
        calc
          _ = ((R.card:ℝ)-k)/R.card := by field_simp [Rpos.ne']
          _ ≤ ((R.card:ℝ)-k)/k := div_le_div_of_nonneg_left (sub_nonneg.mpr hR) hkR hR
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [le_max_left (Y R-m) 0,hY,hm]) hkR.le
    have row (R : Finset (Fin n)) : ν R-ν R*f R≤ (ν R*max (Y R-m) 0+ν R)/(k:ℝ) := by
      by_cases hit : i∈R
      · calc
          _ = ν R*(1-f R) := by ring
          _ ≤ ν R*((max (Y R-m) 0+1)/(k:ℝ)) := mul_le_mul_of_nonneg_left (point R hit) (hn R)
          _ = _ := by ring
      · simp [ν,hit]
    have bound := sum_le_sum (s:=univ) (fun R _ => row R)
    simp only [sum_sub_distrib,← sum_div,sum_add_distrib,h₀] at bound
    have hscore : c≤ ∑ R,ν R*f R := by
      dsimp only [c]
      have er : (∑ R,ν R*max (Y R-m) 0)+1≤ s/2+1 := by linarith only [centered]
      have loss := bound.trans (div_le_div_of_nonneg_right er hkR.le)
      linarith only [loss]
    have dominate (R : Finset (Fin n)) : x i*(ν R*f R)≤ μ R*f R := by
      by_cases hit : i∈R
      · dsimp only [ν]; rw [if_pos hit,← mul_assoc,show x i*(μ R/x i)=μ R by field_simp]
      · simp only [ν,if_neg hit,zero_mul,mul_zero]; exact mul_nonneg (hμ R) (hf R)
    change c*x i≤ ∑ R,μ R*f R
    calc
      _ ≤ x i*(∑ R,ν R*f R) := by rw [mul_comm c]; exact mul_le_mul_of_nonneg_left hscore hi.le
      _ = ∑ R,x i*(ν R*f R) := mul_sum ..
      _ ≤ _ := sum_le_sum (fun R _ => dominate R)
  have hi : c≤ 1 := by dsimp only [c]; linarith only [show 0≤ (s/2+1)/(k:ℝ) by positivity]
  exact le_csSup (s:={d : ℝ | d ∈ Set.Icc 0 1 ∧ prior_blind_contention_guarantee t k d})
    ⟨1,fun _ h => h.1.2⟩ ⟨⟨le_of_not_ge hc,hi⟩,feasible⟩
