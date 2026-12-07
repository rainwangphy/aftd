import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.ParallelAssignmentSquaredLoadIdentity
import AFTD.Kb.Tcs.WaterFillingSelectedJobsDualBound
import AFTD.Kb.Tcs.WaterFillingGPositiveHomogeneity
import AFTD.Kb.Tcs.ParallelGreedyLastJobs
import AFTD.Kb.Tcs.WaterFillingTwoPoolCrudePrefix
import AFTD.Kb.Tcs.WaterFillingNormalizedTwoPoolPrefix
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# water_filling_two_pool_prefix_cost

Topic: approximation   Node: a1f625be90c1

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

A fixed mixture of greedy and reserved assignments satisfies a strict improvement at any nonempty prefix, including a prefix with an idle greedy machine.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_two_pool_prefix_cost_mean_dual {m n : ℕ} (hm : 0 < m) (S : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) :
    (∑ j ∈ S,p j)^2 ≤ (m:ℝ)*water_filling_g m (fun j => if j ∈ S then p j else 0) := by
  let u := fun j => if j ∈ S then p j else 0
  let t := ∑ j ∈ S,p j
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn : 0 ≤ t := sum_nonneg (fun j _ => hp _)
  have hp' (j) : 0 ≤ u j := by dsimp [u]; split <;> simp_all
  have h := water_filling_selected_jobs_dual_bound m n hm u hp' ∅ (by simp) (t/m) (div_nonneg hn hm'.le)
  have ht : ∑ j,u j = t := by simp [u,t]
  simp only [ht,sum_empty,add_zero] at h
  have hh := mul_le_mul_of_nonneg_left h hm'.le
  have hcalc : (m:ℝ)*(2*(t/m)*t-m*(t/m)^2) = t^2 := by field_simp; ring
  simpa only [hcalc] using hh
private theorem water_filling_two_pool_prefix_cost_idle_assignment {m n : ℕ} (S : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (A : Fin n → Fin m)
    (hmin : ∀ j ∈ S, ∀ i : Fin m, (∑ k ∈ S with k < j ∧ A k=A j,p k) ≤
      ∑ k ∈ S with k < j ∧ A k=i,p k)
    (idle : Fin m) (hi : (∑ k ∈ S with A k=idle,p k)=0) :
    (∑ i : Fin m,(∑ j ∈ S with A j=i,p j)^2) = ∑ j ∈ S,(p j)^2 ∧
      (∑ j ∈ S,(p j)^2) ≤ water_filling_g m (fun j => if j ∈ S then p j else 0) := by
  classical
  have hs (j : Fin n) (hj : j ∈ S) : (∑ k ∈ S with k < j ∧ A k=A j,p k)=0 := by
    have hsub : S.filter (fun k => k<j ∧ A k=idle) ⊆ S.filter (fun k => A k=idle) :=
      fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2.2⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := p) hsub (fun k _ _ => (hp k).le)
    exact le_antisymm ((hmin j hj idle).trans (hle.trans_eq hi)) (sum_nonneg (fun k _ => (hp k).le))
  have hac : ∀ j ∈ S, ∀ k ∈ S, j < k → A j ≠ A k := by
    intro j hj k hk hjk h
    have hmem : j ∈ S.filter (fun z => z < k ∧ A z=A k) := mem_filter.mpr ⟨hj,hjk,h⟩
    have hb := single_le_sum (f := p) (fun z _ => (hp z).le)
        (show j ∈ S.filter (fun z => z < k ∧ A z=A k) from hmem)
    linarith only [hb,hs k hk,hp j]
  have hj : Set.InjOn A (S : Set (Fin n)) := by
    intro j hj k hk heq
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim (hac j hj k hk h heq)
    · exact h
    · exact False.elim (hac k hk j hj h heq.symm)
  have hc : S.card ≤ m := by
    simpa using card_le_card_of_injOn (s := S) (t := univ) A (fun _ _ => mem_univ _) hj
  constructor
  · simp_rw [sum_filter]
    have hid := parallel_assignment_squared_load_identity S p A
    have h0 := sum_eq_zero (s := S) (f := fun j => p j*(∑ k ∈ S with k<j ∧ A k=A j,p k))
        (fun j hj => by rw [hs j hj,mul_zero])
    simpa [h0] using hid
  · have hm : 1 ≤ m := by have := idle.isLt; omega
    let u := fun j => if j ∈ S then p j else 0
    have hn (j) : 0 ≤ u j := by dsimp [u]; by_cases hj : j ∈ S <;> simp [hj,(hp j).le]
    have h := water_filling_selected_jobs_dual_bound m n hm u hn S hc 0 le_rfl
    have he (j) (hj : j ∈ S) : (max (u j-0) 0)^2=(p j)^2 := by simp [u,hj,max_eq_left (hp j).le]
    rw [sum_congr rfl he] at h
    simpa using h
private theorem water_filling_two_pool_prefix_cost_constant_margin : 1+2*(1/10^21:ℝ) ≤ (1+Real.sqrt 2)/2-1/10^24 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  nlinarith
private theorem water_filling_two_pool_prefix_cost_rescale_g {m n : ℕ} (S : Finset (Fin n)) (p : Fin n → ℝ)
    (d : ℝ) (hd : 0 < d) :
    water_filling_g m (fun j => if j ∈ S then p j/d else 0) =
      water_filling_g m (fun j => if j ∈ S then p j else 0)/d^2 := by
  let u := fun j => if j ∈ S then p j else 0
  have he : (fun j => if j ∈ S then p j/d else 0) = (fun j => d⁻¹*u j) := by
    funext j; by_cases hj : j ∈ S <;> simp [u,hj,div_eq_inv_mul]
  rw [he, water_filling_g_positive_homogeneity _ _ (inv_pos.mpr hd)]
  dsimp [u]; ring

theorem water_filling_two_pool_prefix_cost {m n : ℕ} [NeZero m] (hm : 0 < m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (S P : Finset (Fin n)) (hSn : S.Nonempty) (R : Finset (Fin m))
    (hS : ∀ j ∈ S, Iio j ⊆ S) (hPS : P ⊆ S)
    (hclass : ∀ j ∈ S, j ∈ P ↔ (∑ k ∈ Iio j,p k) ≤ (m:ℝ)*p j)
    (hr0 : 1/3 ≤ (R.card : ℝ)/m) (hr1 : (R.card : ℝ)/m ≤ 1/2)
    (A M : Fin n → Fin m)
    (hA : ∀ j ∈ S, ∀ i, (∑ k ∈ S with k<j ∧ A k=A j,p k) ≤ ∑ k ∈ S with k<j ∧ A k=i,p k)
    (s : Fin n → ℝ)
    (hpmin : ∀ k ∈ P, s k = ∑ j ∈ P with j < k ∧ M j=M k,p j)
    (hRmin : ∀ k ∈ P, ∀ i ∈ R, s k ≤ ∑ j ∈ P with j < k ∧ M j=i,p j)
    (hHmin : ∀ k ∈ S \ P, ∀ i ∈ Rᶜ, s k ≤ ∑ j ∈ S \ P with j < k ∧ M j=i,p j)
    (hs : ∀ j ∈ S,s j=(∑ k ∈ S with k<j ∧ M k=M j,p k)) :
    let Q := ∑ j ∈ S,(p j)^2
    let E := fun (N : Fin n → Fin m) => ∑ i : Fin m, (∑ j ∈ S with N j=i,p j)^2
    Q+(1-1/10^21)*E A+(1/10^21)*E M ≤
      ((1+Real.sqrt 2)/2-1/10^24)*(Q+water_filling_g m (fun j => if j ∈ S then p j else 0)) := by
  classical
  let L := fun i => ∑ j ∈ S with A j=i, p j
  let E := fun (N : Fin n → Fin m) => ∑ i : Fin m, (∑ j ∈ S with N j=i,p j)^2
  let Q := ∑ j ∈ S,(p j)^2
  let g := water_filling_g m (fun j => if j ∈ S then p j else 0)
  change Q+(1-1/10^21)*E A+(1/10^21)*E M ≤ ((1+Real.sqrt 2)/2-1/10^24)*(Q+g)
  obtain ⟨t,_,hmin⟩ := exists_min_image (univ : Finset (Fin m)) L univ_nonempty
  let d := L t
  have hd0 : 0 ≤ d := sum_nonneg (fun j _ => (hp j).le)
  have hdmin (i : Fin m) : d ≤ L i := hmin i (mem_univ _)
  have hcost : E M=Q+2*(∑ j ∈ S, p j*s j) := by
    have hh := parallel_assignment_squared_load_identity S p M
    simp only [← sum_filter] at hh
    change E M = Q+2*(∑ j ∈ S, p j*(∑ k ∈ S with k<j ∧ M k=M j,p k)) at hh
    simpa only [sum_congr rfl (fun j hj => congrArg (fun z => p j*z) (hs j hj).symm)] using hh
  rcases eq_or_lt_of_le hd0 with hzero | hd
  · have hi := water_filling_two_pool_prefix_cost_idle_assignment S p hp A hA t (show L t=0 from hzero.symm)
    change E A=Q ∧ Q ≤ g at hi
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hR : (m:ℝ) ≤ 3*R.card := by
      have h := (le_div_iff₀ hm').mp hr0; linarith
    have hH : (m:ℝ) ≤ 3*Rᶜ.card := by
      rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using R.card_le_univ)]
      have h := (div_le_iff₀ hm').mp hr1; linarith
    have hq0 : 0 ≤ Q := sum_nonneg (fun j _ => sq_nonneg _)
    have hcoarse := water_filling_two_pool_crude_prefix hm p s (fun j => (hp j).le) M S P R hPS hR hH
      hRmin hHmin Q g hq0 (water_filling_two_pool_prefix_cost_mean_dual hm S p (fun j => (hp j).le))
    have hc := mul_le_mul_of_nonneg_right water_filling_two_pool_prefix_cost_constant_margin (show 0 ≤ Q+g by linarith [hi.2])
    linarith only [hi.1,hi.2,hcoarse,hcost,hc]
  · let p' := fun j => p j/d
    let s' := fun j => s j/d
    have hp' (j) : 0 < p' j := div_pos (hp j) hd
    have pos (i) : 0 < L i := hd.trans_le (hdmin i)
    obtain ⟨e,hinj,he,hfinal⟩ := parallel_greedy_last_jobs S p (fun j => (hp j).le) A hA pos
    have hclass' (j) (hj : j ∈ S) : j ∈ P ↔ (∑ k ∈ Iio j,p' k) ≤ (m:ℝ)*p' j := by
      simpa only [p', ← sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hd] using hclass j hj
    have hload (i : Fin m) : 1 ≤ (∑ j ∈ S with A j=i,p' j) ∧
        (∑ j ∈ S with A j=i,p' j) ≤ 1+p' (e i) := by
      simp only [p', ← sum_div]
      change 1 ≤ L i/d ∧ L i/d ≤ 1+p (e i)/d
      constructor
      · exact (one_le_div hd).mpr (hdmin i)
      · calc
          L i/d ≤ (d+p (e i))/d := div_le_div_of_nonneg_right (hfinal i t) hd.le
          _ = _ := by rw [add_div,div_self hd.ne']
    have hR' (k) (hk : k ∈ P) (i) (hi : i ∈ R) : s' k ≤ ∑ j ∈ P with j<k ∧ M j=i,p' j := by
      simpa only [s',p',← sum_div,div_le_div_iff_of_pos_right hd] using hRmin k hk i hi
    have hH' (k) (hk : k ∈ S \ P) (i) (hi : i ∈ Rᶜ) : s' k ≤ ∑ j ∈ S \ P with j<k ∧ M j=i,p' j := by
      simpa only [s',p',← sum_div,div_le_div_iff_of_pos_right hd] using hHmin k hk i hi
    have hpm (k) (hk : k ∈ P) : s' k = ∑ j ∈ P with j<k ∧ M j=M k,p' j := by
      simp only [s',p',← sum_div,hpmin k hk]
    have escale (N : Fin n → Fin m) :
        (∑ i : Fin m,(∑ j ∈ S with N j=i,p' j)^2) = E N/d^2 := by
      simp only [p',E,← sum_div,div_pow]
    have qscale : (∑ j ∈ S,(p' j)^2) = Q/d^2 := by simp only [p',Q,div_pow,← sum_div]
    have hcost' : (∑ i : Fin m,(∑ j ∈ S with M j=i,p' j)^2) =
        (∑ j ∈ S,(p' j)^2)+2*(∑ j ∈ S,p' j*s' j) := by
      rw [escale,qscale,hcost]
      simp only [p',s',div_mul_div_comm,← sq,← sum_div]
      ring
    have h := water_filling_normalized_two_pool_prefix hm p' hp' S P hSn R hS hPS hclass' hr0 hr1 A M s'
      e hinj (fun i => (he i).1) hload hpm hR' hH' hcost'
    dsimp only at h
    rw [escale,escale,qscale,water_filling_two_pool_prefix_cost_rescale_g (m := m) S p d hd] at h
    change Q/d^2+(1-1/10^21)*(E A/d^2)+(1/10^21)*(E M/d^2) ≤ _*(Q/d^2+g/d^2) at h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg d)
    field_simp [hd.ne'] at hh
    linarith only [hh]
