import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.WaterFillingSelectedJobsDualBound
import AFTD.Kb.Tcs.WaterFillingGreedyNearEqualityStructure
import AFTD.Kb.Tcs.WaterFillingNearPrefixEnergyCap
import AFTD.Kb.Tcs.WaterFillingReserveUniformMixture
import AFTD.Kb.Tcs.WaterFillingNormalizedGreedyEnergyBound
import AFTD.Kb.Tcs.WaterFillingTwoPoolCrudePrefix
import AFTD.Kb.Tcs.WaterFillingMarkedPrefixSaving
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# water_filling_normalized_two_pool_prefix

Topic: approximation   Node: d6bd5293d645

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

Compare two fixed assignments on a prefix whose minimum ordinary greedy load equals one. The second assignment sends jobs above the prior average volume to a reserved pool and uses least load within each pool.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_normalized_two_pool_prefix_norm_mass {m n : ℕ} (M : Fin n → Fin m) (S : Finset (Fin n)) (p : Fin n → ℝ) :
    (∑ i : Fin m, ∑ j ∈ S with M j=i,p j) = ∑ j ∈ S,p j :=
  sum_fiberwise_of_maps_to (fun j _ => mem_univ (M j)) _

theorem water_filling_normalized_two_pool_prefix {m n : ℕ} [NeZero m]
    (hm : 0 < m) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (S P : Finset (Fin n)) (hSn : S.Nonempty) (R : Finset (Fin m))
    (hS : ∀ j ∈ S, Iio j ⊆ S) (hPS : P ⊆ S)
    (hclass : ∀ j ∈ S, j ∈ P ↔ (∑ k ∈ Iio j,p k) ≤ (m:ℝ)*p j)
    (hr0 : 1/3 ≤ (R.card : ℝ)/m) (hr1 : (R.card : ℝ)/m ≤ 1/2)
    (A M : Fin n → Fin m) (s : Fin n → ℝ)
    (e : Fin m → Fin n) (hinj : Function.Injective e) (he : ∀ i, e i ∈ S)
    (hload : ∀ i, 1 ≤ (∑ j ∈ S with A j=i,p j) ∧
      (∑ j ∈ S with A j=i,p j) ≤ 1+p (e i))
    (hpmin : ∀ k ∈ P, s k = ∑ j ∈ P with j < k ∧ M j=M k,p j)
    (hRmin : ∀ k ∈ P, ∀ i ∈ R, s k ≤ ∑ j ∈ P with j < k ∧ M j=i,p j)
    (hHmin : ∀ k ∈ S \ P, ∀ i ∈ Rᶜ, s k ≤ ∑ j ∈ S \ P with j < k ∧ M j=i,p j)
    (hcost : (∑ i : Fin m, (∑ j ∈ S with M j=i,p j)^2) =
      (∑ j ∈ S,(p j)^2)+2*(∑ j ∈ S,p j*s j)) :
    let Q := ∑ j ∈ S,(p j)^2
    let E := fun (N : Fin n → Fin m) => ∑ i : Fin m, (∑ j ∈ S with N j=i,p j)^2
    Q+(1-1/10^21)*E A+(1/10^21)*E M ≤
      ((1+Real.sqrt 2)/2-1/10^24)*(Q+water_filling_g m (fun j => if j ∈ S then p j else 0)) := by
  classical
  let z : ℝ := m
  have hz : 0 < z := by dsimp [z]; exact_mod_cast hm
  let U := fun j => if j ∈ S then p j else 0
  let load := fun i => ∑ j ∈ S with A j=i, p j
  let x := fun i => load i-1
  let l := fun i => p (e i)
  let T := 𝔼 i, (1+x i)
  let Q := (∑ j ∈ S,(p j)^2)/z
  let g := water_filling_g m U/z
  let a := 𝔼 i, (1+x i)^2
  let b := (∑ i : Fin m, (∑ j ∈ S with M j=i,p j)^2)/z
  let r := (R.card : ℝ)/z
  let J := univ.image e
  let K := univ.filter (fun i => 2 ≤ l i)
  let G := K.image e
  let q := 𝔼 i, (if 2 ≤ l i then (1:ℝ) else 0)
  let u := fun i => if 2 ≤ l i then l i else 0
  let B := 𝔼 i,u i
  let Z := 𝔼 i,(u i)^2
  have mass (f : Fin m → ℝ) : z*(𝔼 i,f i)=∑ i, f i := by
    simpa [z] using Fintype.card_mul_expect f
  have hx (i) : 0 ≤ x i := sub_nonneg.mpr (hload i).1
  have hxl (i) : x i ≤ l i := by dsimp [x,load,l]; linarith [(hload i).2]
  have hxx (i) : 1+x i=load i := by dsimp [x]; ring
  have hT : ∑ j ∈ S,p j = z*T := by
    rw [show z*T = ∑ i, (1+x i) from mass _]
    simp_rw [hxx]
    exact (water_filling_normalized_two_pool_prefix_norm_mass A S p).symm
  have hQ : ∑ j ∈ S,(p j)^2 = z*Q := by dsimp [Q]; field_simp
  have hga : water_filling_g m U = z*g := by dsimp [g]; field_simp
  have hca : (∑ i : Fin m,(∑ j ∈ S with A j=i,p j)^2) = z*a := by
    dsimp only [a]; rw [mass]; simp_rw [hxx]; rfl
  have hcb : (∑ i : Fin m,(∑ j ∈ S with M j=i,p j)^2) = z*b := by dsimp [b]; field_simp
  have hJS : J ⊆ S := by
    intro j hj; obtain ⟨i,_,rfl⟩ := mem_image.mp hj; exact he _
  have hGS : G ⊆ S := by
    intro j hj; obtain ⟨i,_,rfl⟩ := mem_image.mp hj; exact he _
  have hsize (j) (hj : j ∈ G) : 2 ≤ p j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have hq : (G.card:ℝ)=z*q := by
    rw [show z*q=∑ i : Fin m, if 2 ≤ l i then (1:ℝ) else 0 from mass _, ← sum_filter]
    simp [G,card_image_of_injective _ hinj,K]
  have hB : ∑ j ∈ G,p j=z*B := by
    rw [show z*B=∑ i,u i from mass _]
    simp only [G,sum_image hinj.injOn,K,sum_filter,u,l]
  have hZ : ∑ j ∈ G,(p j)^2=z*Z := by
    rw [show z*Z=∑ i,u i^2 from mass _]
    simp only [G,sum_image hinj.injOn,K,sum_filter,u,l,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  have hsuml (f : ℝ → ℝ) : ∑ j ∈ J, f (p j) = ∑ i, f (l i) := by simp [J,sum_image hinj.injOn,l]
  have hQlast : (𝔼 i,l i^2) ≤ Q := by
    apply le_of_mul_le_mul_left _ hz
    rw [mass,← hQ,← hsuml (fun y => y^2)]
    exact sum_le_sum_of_subset_of_nonneg hJS (fun j _ _ => sq_nonneg _)
  have hg (v : ℝ) (hv : 0 ≤ v) : 2*v*T-v^2+(𝔼 i,(max (l i-v) 0)^2) ≤ g := by
    have hJ : J.card ≤ m := by simp [J,card_image_of_injective _ hinj]
    have hn (j : Fin n) : 0 ≤ U j := by dsimp [U]; split <;> simp_all [le_of_lt]
    have h := water_filling_selected_jobs_dual_bound m n hm U hn J hJ v hv
    have hsumu : ∑ j,U j = z*T := by simpa [U] using hT
    have hu : ∑ j ∈ J, (max (U j-v) 0)^2 = ∑ j ∈ J,(max (p j-v) 0)^2 := by
      exact sum_congr rfl (fun j hj => by simp [U,hJS hj])
    rw [hsumu,hu,hsuml (fun y => (max (y-v) 0)^2),← mass (fun i => (max (l i-v) 0)^2),hga] at h
    apply le_of_mul_le_mul_left _ hz
    change _ ≤ z*g
    dsimp only [z] at h ⊢
    linarith only [h]
  have hg0 : (𝔼 i,l i^2) ≤ g := by
    have h := hg 0 le_rfl
    simpa [max_eq_left (hp (e _)).le,l] using h
  have hgg : T^2 ≤ g := by
    have ht0 : 0 ≤ T := by rw [show T=(𝔼 i,(1+x i)) from rfl]; exact expect_nonneg (fun i _ => by linarith [hx i])
    have h := hg T ht0
    have hn := expect_nonneg (s := (univ : Finset (Fin m))) (f := fun i => (max (l i-T) 0)^2) (fun i _ => sq_nonneg _)
    linarith only [hn,h]
  have hQpos : 0 < Q := by dsimp [Q]; exact div_pos (sum_pos (fun j _ => sq_pos_of_pos (hp j)) hSn) hz
  have hden : 0 < Q+g := by nlinarith [sq_nonneg T]
  have hA := water_filling_normalized_greedy_energy_bound x l hx hxl Q g hQlast (hg _ (Real.sqrt_nonneg _))
  change Q+a ≤ (1+Real.sqrt 2)/2*(Q+g) at hA
  have hR : (R.card:ℝ)=z*r := by dsimp only [r]; rw [mul_comm z,div_mul_cancel₀ _ hz.ne']
  have hcc : (Rᶜ.card:ℝ)=z*(1-r) := by
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using R.card_le_univ)]
    dsimp only [z] at hR ⊢; linarith
  have hccpos : 0 < (Rᶜ.card:ℝ) := by rw [hcc]; exact mul_pos hz (by change r ≤ 1/2 at hr1; linarith)
  have hRpos : 0 < (R.card:ℝ) := by rw [hR]; exact mul_pos hz (by change 1/3 ≤ r at hr0; linarith)
  have hBcost : z*b=z*Q+2*(∑ j ∈ S,p j*s j) := by rw [← hcb,← hQ,hcost]
  have hcoarse : Q+b ≤ 3*(Q+g) := by
    have hs : (∑ j ∈ S,p j)^2 ≤ z*(z*g) := by
      rw [hT]
      nlinarith only [mul_le_mul_of_nonneg_left hgg (sq_nonneg z)]
    have hcr := water_filling_two_pool_crude_prefix hm p s (fun j => (hp j).le) M S P R hPS
      (by change z ≤ 3*(R.card:ℝ); rw [hR]; change 1/3 ≤ r at hr0; nlinarith [mul_le_mul_of_nonneg_left hr0 hz.le])
      (by change z ≤ 3*(Rᶜ.card:ℝ); rw [hcc]; change r ≤ 1/2 at hr1; nlinarith [mul_le_mul_of_nonneg_left hr1 hz.le])
      hRmin hHmin (z*Q) (z*g) (mul_nonneg hz.le hQpos.le) hs
    apply le_of_mul_le_mul_left _ hz
    linarith only [hcr,hBcost]
  have near (h : ((1+Real.sqrt 2)/2-1/10^20)*(Q+g) < Q+a) : Q+g ≤ 110 ∧ b+3/10 ≤ a := by
    have v2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have v0 := Real.sqrt_nonneg (2:ℝ)
    have vlo : 1414/1000 ≤ Real.sqrt 2 := by nlinarith
    have hcap := water_filling_near_prefix_energy_cap x l hx hxl Q g hQpos.le hg0
      (by change 6/5*(Q+g) ≤ Q+a; nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 2-1414/1000 by linarith) hden.le])
    have hs := water_filling_greedy_near_equality_structure x l hx hxl Q g hQlast hg
        (by change _ -(a+Q) ≤ _; linarith only [h,hcap])
    change 28/100 ≤ q ∧ q ≤ 30/100 ∧ T ≤ 7/4 ∧ |T-B-1| ≤ 1/500 ∧
      |B-(1+Real.sqrt 2)*q| ≤ 1/500 ∧ Q-Z ≤ 1/10^12 ∧ 1+2*B+Z-1/500 ≤ a at hs
    obtain ⟨hq0,hq1,ht,hwork,hbig,hsq,ha⟩ := hs
    exact ⟨hcap,water_filling_marked_prefix_saving hm p s (fun j => (hp j).le) M S P G R
      hS hPS hGS hsize hclass hpmin hRmin hHmin q r T B Z Q a b hq hR hT hB hZ hQ hBcost
      hr0 hr1 hq0 hq1 ht hwork hbig hsq ha⟩
  have heq := water_filling_reserve_uniform_mixture Q g a b hden hA hcoarse near
  change _ ≤ ((1+Real.sqrt 2)/2-1/10^24)*(_+water_filling_g m U)
  dsimp only
  rw [hQ,hca,hcb,hga]
  linarith only [mul_le_mul_of_nonneg_left heq hz.le]
