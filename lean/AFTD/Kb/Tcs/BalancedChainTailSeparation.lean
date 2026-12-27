import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainTailDerivative

/-!
# balanced_chain_tail_separation

Topic: combinatorics   Node: 129579c46f6f

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For independent positive labels on 2m sites with positive m and site probabilities between 1/4 and 3/4 before and after, increase each probability by at least a with at most m/100000 exceptions, changing every probability by at most 32a in absolute value. If 4ma is at least one, the upper tail at m increases by at least 1/1024 of the original probability of exactly m.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_drift_sum {m : ℕ} (a : ℝ) (ap : 0 < a)
    (p q v : Fin (2*m) → ℝ)
    (bounds : ∀ i, 1/4 ≤ v i ∧ v i ≤ 3/4 ∧ |q i - p i| ≤ 32*a)
    (few : 100000 * (univ.filter (fun i => q i - p i < a)).card ≤ m)
    (S : Finset (Fin (2*m))) (size : S.card = m) :
    (m:ℝ)*a ≤ ∑ i ∈ S, (q i - p i) / v i := by
  let B := S.filter (fun i => q i - p i < a)
  have bc : 390 * B.card ≤ m := by
    have h : B.card ≤ (univ.filter (fun i => q i - p i < a)).card :=
      card_le_card (filter_subset_filter _ (subset_univ S))
    omega
  have br : (390 : ℝ) * B.card ≤ (m : ℝ) := by exact_mod_cast bc
  have step (i : Fin (2*m)) :
      4*a/3 - (if q i - p i < a then 130*a else 0) ≤ (q i - p i) / v i := by
    obtain ⟨lo,hi,dev⟩ := bounds i
    have pos : 0 < v i := by linarith
    split_ifs with bad
    · have low : -128*a ≤ (q i - p i) / v i := by
        apply (le_div_iff₀ pos).mpr
        linarith only [(abs_le.mp dev).1, mul_le_mul_of_nonneg_left lo ap.le]
      linarith only [low,ap]
    · apply (le_div_iff₀ pos).mpr
      linarith only [le_of_not_gt bad, mul_le_mul_of_nonneg_left hi ap.le]
  calc
    _ ≤ ∑ i ∈ S, (4*a/3 - (if q i - p i < a then 130*a else 0)) := by
      have eq : (∑ i ∈ S, if q i - p i < a then 130*a else 0) = ∑ _i ∈ B, 130*a := by
        exact (sum_filter (s := S) (fun i => q i - p i < a) (fun _ => 130*a)).symm
      rw [sum_sub_distrib,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,size]
      linarith only [mul_le_mul_of_nonneg_right br ap.le]
    _ ≤ _ := sum_le_sum (fun i _ => step i)

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_mass_lower {m : ℕ} (hm : 0 < m) (a s : ℝ) (ap : 0 < a)
    (sp : 0 ≤ s) (se : 512*(m:ℝ)*a*s ≤ 1) (p q : Fin (2*m) → ℝ)
    (bounds : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4 ∧ 1/4 ≤ q i ∧ q i ≤ 3/4 ∧ |q i - p i| ≤ 32*a)
    (S : Finset (Fin (2*m))) :
    let v := fun i => p i + s*(q i - p i)
    (∏ i, if i ∈ S then p i else 1-p i) ≤ 2 * ∏ i, if i ∈ S then v i else 1-v i := by
  intro v
  let u := 128*a*s
  have un : 0 ≤ u := by unfold u; positivity
  have up : (m:ℝ) * u ≤ 1/4 := by unfold u; nlinarith only [se]
  have ul : u ≤ 1/4 := by
    have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    exact (one_mul u).symm.le.trans ((mul_le_mul_of_nonneg_right h un).trans up)
  have power : (1:ℝ)/2 ≤ (1-u)^(2*m) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ -u by linarith only [ul]) (2*m))
    push_cast
    nlinarith only [up]
  let x (i : Fin (2*m)) := if i ∈ S then p i else 1-p i
  let y (i : Fin (2*m)) := if i ∈ S then v i else 1-v i
  have xmin (i : Fin (2*m)) : 1/4 ≤ x i := by
    obtain ⟨lo,hi,_⟩ := bounds i
    unfold x
    split <;> linarith only [lo,hi]
  have xn (i : Fin (2*m)) : 0 ≤ x i := by linarith only [xmin i]
  have step (i : Fin (2*m)) : (1-u)*x i ≤ y i := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bounds i).2.2.2.2
    have drop : x i - 32*a*s ≤ y i := by
      unfold x y v
      split
      · nlinarith only [mul_le_mul_of_nonneg_left lo sp]
      · nlinarith only [mul_le_mul_of_nonneg_left hi sp]
    have frac : 32*a*s ≤ u*x i := by
      have t := mul_le_mul_of_nonneg_left (xmin i) un
      unfold u at t ⊢
      nlinarith only [t]
    nlinarith only [frac,drop]
  have prod : (1-u)^(2*m) * (∏ i, x i) ≤ ∏ i, y i := by
    calc
      _ = ∏ i, (1-u)*x i := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      _ ≤ _ := prod_le_prod (fun i _ => mul_nonneg (by linarith only [ul]) (xn i))
        (fun i _ => step i)
  have h := (mul_le_mul_of_nonneg_right power (prod_nonneg (s := univ) (f := x)
    (fun i _ => xn i))).trans prod
  change (∏ i, x i) ≤ 2 * ∏ i, y i
  linarith only [h]

open Finset in
set_option maxHeartbeats 2700000 in
theorem balanced_chain_tail_separation {m : ℕ} (hm : 0 < m)
    (p q : Fin (2*m) → ℝ) (a : ℝ) (gap : 1 ≤ (4 : ℝ)*m*a)
    (bounds : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4 ∧ 1/4 ≤ q i ∧ q i ≤ 3/4 ∧
      |q i - p i| ≤ 32*a)
    (few : 100000 * (univ.filter (fun i => q i - p i < a)).card ≤ m) :
    let mass := fun (v : Fin (2*m) → ℝ) (S : Finset (Fin (2*m))) =>
      ∏ i, if i ∈ S then v i else 1-v i
    (∑ S ∈ univ.filter (fun S : Finset (Fin (2*m)) => S.card = m), mass p S) ≤
      (1024 : ℝ) * ((∑ S ∈ univ.filter (fun S : Finset (Fin (2*m)) => m ≤ S.card), mass q S) -
        (∑ S ∈ univ.filter (fun S : Finset (Fin (2*m)) => m ≤ S.card), mass p S)) := by
  intro mass
  let T := univ.filter (fun S : Finset (Fin (2*m)) => m ≤ S.card)
  let P := univ.filter (fun S : Finset (Fin (2*m)) => S.card = m)
  let v := fun (s : ℝ) i => p i+s*(q i-p i)
  let F := fun s => ∑ S ∈ T, mass (v s) S
  let G := fun s => ∑ S ∈ P, mass (v s) S * ∑ i ∈ S, (q i-p i) / v s i
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have ap : 0 < a := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos mp.le h]
  have vv (s : ℝ) (sp : 0 ≤ s) (su : s ≤ 1) (i) :
      1/4 ≤ v s i ∧ v s i ≤ 3/4 ∧ |q i - p i| ≤ 32*a := by
    obtain ⟨p1,p2,q1,q2,x⟩ := bounds i
    unfold v
    refine ⟨?_,?_,x⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr p1),
        mul_nonneg sp (sub_nonneg.mpr q1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr p2),
      mul_nonneg sp (sub_nonneg.mpr q2)]
  have diff (s : ℝ) (sp : 0 ≤ s) (su : s ≤ 1) : HasDerivAt F (G s) s := by
    apply balanced_chain_tail_derivative m p (fun i => q i-p i) s
    intro i
    change v s i ≠ 0
    linarith [(vv s sp su i).1]
  have growth (s : ℝ) (sp : 0 ≤ s) (su : s ≤ 1) :
      (∑ S ∈ P, mass (v s) S) * (m*a) ≤ G s := by
    rw [sum_mul]
    refine sum_le_sum ?_
    intro S hs
    apply mul_le_mul_of_nonneg_left (balanced_chain_drift_sum a ap p q (v s)
      (vv s sp su) few S (mem_filter.mp hs).2)
    apply prod_nonneg
    intro i _
    obtain ⟨l,u,-⟩ := vv s sp su i
    split <;> linarith
  have slope (x y : ℝ) (xp : 0 ≤ x) (xy : x < y) (yu : y ≤ 1) :
      ∃ s : ℝ, x < s ∧ s < y ∧ G s * (y-x) = F y - F x := by
    obtain ⟨s,⟨xs,sy⟩,e⟩ := exists_hasDerivAt_eq_slope F G xy
      (fun z hz => (diff z (xp.trans hz.1) (hz.2.trans yu)).continuousAt.continuousWithinAt)
      (fun z hz => diff z (xp.trans hz.1.le) (hz.2.le.trans yu))
    exact ⟨s,xs,sy,(eq_div_iff (by linarith : y-x ≠ 0)).mp e⟩
  let r := (512*(m:ℝ)*a)⁻¹
  have rp : 0 < r := by unfold r; positivity
  have unit : 512*(m:ℝ)*a*r = 1 := mul_inv_cancel₀ (by positivity)
  have ru : r < 1 := by
    by_contra! le
    nlinarith [mul_le_mul_of_nonneg_left le (show 0 ≤ 512*(m:ℝ)*a by positivity)]
  obtain ⟨x,xp,xr,ex⟩ := slope 0 r le_rfl rp ru.le
  obtain ⟨y,ry,yu,ey⟩ := slope r 1 rp.le ru le_rfl
  have nonneg : F r ≤ F 1 := by
    have a1 := growth y (rp.le.trans ry.le) yu.le
    have g : 0 ≤ G y := by
      apply le_trans _ a1
      apply mul_nonneg _ (by positivity)
      apply sum_nonneg
      intro S _
      apply prod_nonneg
      intro i _
      obtain ⟨l,u,-⟩ := vv y (rp.le.trans ry.le) yu.le i
      split <;> linarith
    linarith [mul_nonneg g (sub_nonneg.mpr ru.le)]
  have mass0 : (∑ S ∈ P, mass p S) ≤ 2 * ∑ S ∈ P, mass (v x) S := by
    rw [mul_sum]
    apply sum_le_sum
    intro S _
    exact balanced_chain_mass_lower hm a x ap xp.le
      ((mul_le_mul_of_nonneg_left xr.le (by positivity : 0 ≤ 512*(m:ℝ)*a)).trans unit.le)
      p q bounds S
  have main : (∑ S ∈ P, mass p S) ≤ 1024 * (F 1-F 0) := by
    have g := mul_le_mul_of_nonneg_right (growth x xp.le (xr.le.trans ru.le)) rp.le
    have u := congrArg (fun z => (∑ S ∈ P, mass (v x) S)*z) unit
    nlinarith only [mass0,g,u,ex,nonneg]
  have v0 : v 0 = p := by funext i; simp [v]
  have v1 : v 1 = q := by funext i; simp [v]
  unfold F at main
  rw [v0,v1] at main
  exact main
