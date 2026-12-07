import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.ParallelGreedyAssignmentInAllowedSets
import AFTD.Kb.Tcs.WaterFillingSelectedJobsDualBound
import AFTD.Kb.Tcs.WaterFillingTwoPoolPrefixCost
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# water_filling_two_pool_simultaneous_prefix_bound

Topic: approximation   Node: 575b7c918ba8

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

Every ordered list has two fixed machine assignments whose convex combination improves the ordinary greedy guarantee at every prefix simultaneously.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_two_pool_simultaneous_prefix_bound_mean_dual {m n : ℕ} (hm : 0 < m) (S : Finset (Fin n)) (p : Fin n → ℝ)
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
private theorem water_filling_two_pool_simultaneous_prefix_bound_one_machine_prefix {n : ℕ} (S : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) (M : Fin n → Fin 1) :
    (∑ i : Fin 1, (∑ j ∈ S, if M j=i then p j else 0)^2) ≤
      water_filling_g 1 (fun j => if j ∈ S then p j else 0) := by
  simpa only [Fin.sum_univ_one,Subsingleton.elim (M _) (0:Fin 1),if_true,Nat.cast_one,one_mul]
      using water_filling_two_pool_simultaneous_prefix_bound_mean_dual (m := 1) (by decide) S p hp
private theorem water_filling_two_pool_simultaneous_prefix_bound_constant_margin : 1+2*(1/10^21:ℝ) ≤ (1+Real.sqrt 2)/2-1/10^24 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  nlinarith

theorem water_filling_two_pool_simultaneous_prefix_bound (m n : ℕ) (hm : 1 ≤ m) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) :
    ∃ A B : Fin n → Fin m, ∀ k : Fin n,
      let S := Iic k
      let Q := ∑ j ∈ S,(p j)^2
      let E := fun (N : Fin n → Fin m) => ∑ i : Fin m,(∑ j ∈ S, if N j=i then p j else 0)^2
      Q+(1-1/10^21)*E A+(1/10^21)*E B ≤ ((1+Real.sqrt 2)/2-1/10^24)*
        (Q+water_filling_g m (fun j => if j ∈ S then p j else 0)) := by
  classical
  by_cases he : m=1
  · subst m
    let A := fun _ : Fin n => (0:Fin 1)
    refine ⟨A,A,?_⟩
    intro k
    dsimp only
    have he := water_filling_two_pool_simultaneous_prefix_bound_one_machine_prefix (Iic k) p (fun j => (hp j).le) A
    have hq : 0 ≤ ∑ j ∈ Iic k,(p j)^2 := sum_nonneg (fun j _ => sq_nonneg _)
    have ht := water_filling_two_pool_simultaneous_prefix_bound_mean_dual (m := 1) (by decide) (Iic k) p (fun j => (hp j).le)
    norm_num only [Nat.cast_one,one_mul] at ht
    have h0 : 0 ≤ water_filling_g 1 (fun j => if j ∈ Iic k then p j else 0) := (sq_nonneg _).trans ht
    have hc : (1:ℝ) ≤ (1+Real.sqrt 2)/2-1/10^24 := by linarith [water_filling_two_pool_simultaneous_prefix_bound_constant_margin]
    linarith only [he, mul_le_mul_of_nonneg_right hc (add_nonneg hq h0)]
  have hm2 : 2 ≤ m := by omega
  haveI : NeZero m := ⟨by omega⟩
  let R := (univ : Finset (Fin (m/2))).map (Fin.castLEEmb (Nat.div_le_self m 2))
  have hcard : R.card=m/2 := by simp [R]
  have hr : R.Nonempty := card_pos.mp (by rw [hcard]; omega)
  have hh : Rᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin,hcard]; omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr0 : 1/3 ≤ (R.card:ℝ)/m := by
    rw [le_div_iff₀ hm',hcard]
    have h : m ≤ 3*(m/2) := by omega
    have hc : (m:ℝ) ≤ 3*↑(m/2 : ℕ) := by exact_mod_cast h
    linarith
  have hr1 : (R.card:ℝ)/m ≤ 1/2 := by
    rw [div_le_iff₀ hm',hcard]
    have h : 2*(m/2) ≤ m := by omega
    have hc : 2*(↑(m/2 : ℕ):ℝ) ≤ m := by exact_mod_cast h
    linarith
  let large := fun j : Fin n => (∑ i ∈ Iio j,p i) ≤ (m:ℝ)*p j
  let allowed := fun j => if large j then R else Rᶜ
  obtain ⟨A,_,hA⟩ := parallel_greedy_assignment_in_allowed_sets m n p (fun _ => univ)
        (fun _ => univ_nonempty)
  obtain ⟨M,hM,hmin⟩ := parallel_greedy_assignment_in_allowed_sets m n p allowed
        (fun j => by dsimp [allowed]; split <;> assumption)
  have hmem (j) : M j ∈ R ↔ large j := by
    have h := hM j
    by_cases hL : large j <;> simp_all [allowed]
  refine ⟨A,M,?_⟩
  intro k
  let S := Iic k
  let P := S.filter large
  let s := fun j => ∑ a ∈ S with a < j ∧ M a=M j,p a
  have slo (j) (hj : j ∈ S) : Iio j ⊆ S :=
    fun a ha => mem_Iic.mpr ((mem_Iio.mp ha).le.trans (mem_Iic.mp hj))
  have prev (N : Fin n → Fin m) (j : Fin n) (hj : j ∈ S) (i : Fin m) :
      (∑ a ∈ S with a<j ∧ N a=i,p a) = ∑ a, if a<j ∧ N a=i then p a else 0 := by
    rw [sum_filter]
    apply sum_subset (subset_univ _)
    intro a _ han
    have hnj : ¬ a < j := fun h => han (slo j hj (mem_Iio.mpr h))
    simp [hnj]
  have res (j : Fin n) (i : Fin m) (hi : i ∈ R) :
      P.filter (fun a => a<j ∧ M a=i)=S.filter (fun a => a<j ∧ M a=i) := by
    ext a
    simp only [P,mem_filter]
    constructor
    · rintro ⟨⟨ha,_⟩,hb⟩; exact ⟨ha,hb⟩
    · rintro ⟨ha,hj,e⟩; exact ⟨⟨ha,(hmem a).1 (e ▸ hi)⟩,hj,e⟩
  have rem (j : Fin n) (i : Fin m) (hi : i ∈ Rᶜ) :
      (S \ P).filter (fun a => a<j ∧ M a=i)=S.filter (fun a => a<j ∧ M a=i) := by
    ext a
    simp only [P,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨ha,_⟩,hb⟩; exact ⟨ha,hb⟩
    · rintro ⟨ha,hj,e⟩
      exact ⟨⟨ha,fun h => (mem_compl.mp hi) (e ▸ (hmem a).2 h.2)⟩,hj,e⟩
  have hSP : P ⊆ S := filter_subset _ _
  have hnorm := water_filling_two_pool_prefix_cost hm p hp S P (by exact ⟨k,mem_Iic.mpr le_rfl⟩) R slo hSP
    (fun j hj => by simp [P,hj,large]) hr0 hr1 A M
    (fun j hj i => by simpa only [prev A j hj] using hA j i (mem_univ _)) s
    (fun j hj => by rw [res j _ ((hmem j).2 (mem_filter.mp hj).2)])
    (fun j hj i hi => by
      have hjL := (mem_filter.mp hj).2
      have hjS := hSP hj
      show (∑ a ∈ S with a<j ∧ M a=M j,p a) ≤ _
      rw [res j i hi,prev M j hjS,prev M j hjS]
      exact hmin j i (by simpa [allowed,hjL] using hi))
    (fun j hj i hi => by
      obtain ⟨hjS,hjP⟩ := mem_sdiff.mp hj
      have hjL : ¬ large j := fun h => hjP (mem_filter.mpr ⟨hjS,h⟩)
      show (∑ a ∈ S with a<j ∧ M a=M j,p a) ≤ _
      rw [rem j i hi,prev M j hjS,prev M j hjS]
      exact hmin j i (by simpa [allowed,hjL] using hi))
    (fun _ _ => rfl)
  simpa only [sum_filter,S] using hnorm
