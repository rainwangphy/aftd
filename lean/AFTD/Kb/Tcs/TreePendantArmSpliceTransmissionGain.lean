import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# tree_pendant_arm_splice_transmission_gain

Topic: graphs   Node: 62d33b6e6ccc

Provenance: helper lemma. Independent proof for the path-maximality problem OP-2436. Prior complete tree extremality result is Theorem 3 of https://doi.org/10.5281/zenodo.24574394 .

For positive lengths a ≤ b smaller than the core order p, any integer profile with matched-depth differences 2(b−a)(i+1) satisfies the stated strict bound on loss of ordered-pair dispersion under the pendant-path transmission shifts.
-/

namespace PendantArmGain

private abbrev V (a b p : ℕ) := Fin a ⊕ (Fin b ⊕ Fin p)

private def height {q : ℕ} (i : Fin q) : ℤ := i.val + 1
private def shift (a b p : ℕ) : V a b p → ℤ :=
  Sum.elim (fun i => -2*(b : ℤ)*height i)
    (Sum.elim (fun _ => (a : ℤ)*(p-b-1)) (fun _ => 0))

private def spread {U : Type*} [Fintype U] (x : U → ℤ) : ℤ := ∑ i, ∑ j, |x i - x j|

private theorem sum_height (a : ℕ) :
    2 * (∑ i : Fin a, height i) = (a : ℤ)*(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [height,Fin.val_castSucc,Fin.val_last, Nat.cast_succ] at *
    linarith

private theorem shift_budget (a b p : ℕ) (hp : b < p) :
    (∑ i : V a b p, |shift a b p i|) = (a : ℤ)*b*(p+a-b) := by
  have hyp : (0 : ℤ) ≤ (p : ℤ)-b-1 := by omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [shift, Sum.elim_inl, Sum.elim_inr, abs_zero, Finset.sum_const_zero, add_zero]
  have ha (i : Fin a) : |(-2 : ℤ) * b * height i| = 2*b*height i := by
    have h : 0 ≤ height i := by simp [height]; positivity
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (Int.natCast_nonneg b) h])]
    ring
  simp_rw [ha]
  rw [← Finset.mul_sum]
  simp only [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) hyp), Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination (b : ℤ) * sum_height a

private def slack {U : Type*} (x s : U → ℤ) (i j : U) : ℤ :=
  |(x i+s i)-(x j+s j)| - |x i-x j| + |s i| + |s j|

private theorem slack_nonneg {U : Type*} (x s : U → ℤ) (i j : U) : 0 ≤ slack x s i j := by
  have h := abs_sub_le (x i) (x i + s i) (x j)
  have g := abs_sub_le (x i+s i) (x j+s j) (x j)
  simp [slack]
  grind only [abs_sub_comm, abs_neg, abs_of_nonneg, abs_of_nonpos]

private theorem slack_symm {U : Type*} (x s : U → ℤ) (i j : U) :
    slack x s i j = slack x s j i := by
  unfold slack
  rw [abs_sub_comm (x i+s i),abs_sub_comm (x i)]; ring

private theorem spread_slack {U : Type*} [Fintype U] [DecidableEq U] (x s : U → ℤ) :
    spread (fun i => x i+s i) - spread x =
      (∑ i, ∑ j, if i = j then 0 else slack x s i j) -
      2*((Fintype.card U : ℤ)-1)*(∑ i, |s i|) := by
  have per (i j : U) :
      (if i = j then 0 else slack x s i j) =
      slack x s i j - (if j = i then 2*|s i| else 0) := by
    by_cases e : i = j
    · subst j; simp [slack]; ring
    · simp [e,Ne.symm e]
  simp_rw [per]
  simp [slack,spread,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,
    nsmul_eq_mul]
  ring

private theorem same_arm_credit {a b p : ℕ} (x : V a b p → ℤ) (i j : Fin a) :
    4*(b : ℤ) ≤ slack x (shift a b p) (.inl i) (.inl j) := by
  let s := shift a b p
  let u : V a b p := .inl i
  let v : V a b p := .inl j
  have h := abs_sub_le (x u-x v) ((x u+s u)-(x v+s v)) 0
  have he : x u-x v-((x u+s u)-(x v+s v)) = s v-s u := by ring
  rw [he] at h
  simp only [sub_zero] at h
  change 4*(b : ℤ) ≤ slack x s u v
  unfold slack
  have hsi : s u = -2*(b : ℤ)*height i := rfl
  have hsj : s v = -2*(b : ℤ)*height j := rfl
  simp only [hsi,hsj] at h ⊢
  have hi : 1 ≤ height i := by dsimp [height]; omega
  have hj : 1 ≤ height j := by dsimp [height]; omega
  have bi : (b : ℤ) ≤ b*height i := by nlinarith [mul_nonneg (Int.natCast_nonneg b) (sub_nonneg.mpr hi)]
  have bj : (b : ℤ) ≤ b*height j := by nlinarith [mul_nonneg (Int.natCast_nonneg b) (sub_nonneg.mpr hj)]
  rw [abs_of_nonpos (show -2*(b:ℤ)*height i ≤ 0 by linarith),
      abs_of_nonpos (show -2*(b:ℤ)*height j ≤ 0 by linarith)]
  rcases le_total (b*(height i):ℤ) (b*height j) with hij | hij
  · rw [abs_of_nonpos (show -2*(b:ℤ)*height j - -2*b*height i ≤ 0 by linarith)] at h; linarith
  · rw [abs_of_nonneg (show 0 ≤ -2*(b:ℤ)*height j - -2*b*height i by linarith)] at h; linarith

private theorem paired_credit {a b p : ℕ} (hab : a ≤ b) (hp : b < p)
    (x : V a b p → ℤ)
    (pair : ∀ i : Fin a, x (.inl i) - x (.inr (.inl (i.castLE hab))) = 2*((b:ℤ)-a)*height i)
    (i : Fin a) :
    slack x (shift a b p) (.inl i) (.inr (.inl (i.castLE hab))) =
      4*(a:ℤ)*height i + 2*a*(p-b-1) := by
  let s := shift a b p
  let u : V a b p := .inl i
  let v : V a b p := .inr (.inl (i.castLE hab))
  have he : x u - x v = 2*((b:ℤ)-a)*height i := pair i
  have hf : (x u+s u)-(x v+s v) = -(2*(a:ℤ)*height i + a*(p-b-1)) := by
    have hs : s u = -2*(b:ℤ)*height i := rfl
    have ht : s v = (a:ℤ)*(p-b-1) := rfl
    rw [hs,ht]
    linear_combination he
  have hh : 0 ≤ height i := by dsimp [height]; omega
  have hp' : (0:ℤ) ≤ (p:ℤ)-b-1 := by omega
  have hab' : (0:ℤ) ≤ (b:ℤ)-a := by omega
  change slack x s u v = _
  unfold slack
  rw [he,hf,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  change _ - _ + |(-2)*(b:ℤ)*height i| + |(a:ℤ)*(p-b-1)| = _
  rw [abs_of_nonpos (by nlinarith [mul_nonneg (Int.natCast_nonneg b) hh]),
    abs_of_nonneg (by positivity)]
  ring

private def credit {a b p : ℕ} (hab : a ≤ b) : V a b p → V a b p → ℤ
  | .inl i, .inl j => if i = j then 0 else 2*(b:ℤ)
  | .inl i, .inr (.inl j) => if j = i.castLE hab then 4*(a:ℤ)*height i + 2*a*(p-b-1) else 0
  | _, _ => 0

private theorem credits_bound {a b p : ℕ} (hab : a ≤ b) (hp : b < p)
    (x : V a b p → ℤ)
    (pair : ∀ i : Fin a, x (.inl i) - x (.inr (.inl (i.castLE hab))) = 2*((b:ℤ)-a)*height i)
    (i j : V a b p) :
    credit hab i j + credit hab j i ≤
      if i=j then 0 else slack x (shift a b p) i j := by
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · by_cases h : i=j
    · subst j; simp [credit]
    · simp only [credit,h,Ne.symm h,if_false,Sum.inl.injEq]
      linarith [same_arm_credit x i j]
  · by_cases h : j = i.castLE hab
    · subst j
      simp [credit,paired_credit hab hp x pair i]
    · simp [credit,h,slack_nonneg]
  · simp [credit,slack_nonneg]
  · rw [slack_symm]
    by_cases h : i = j.castLE hab
    · subst i
      simp [credit,paired_credit hab hp x pair j]
    · simp [credit,h,slack_nonneg]
  all_goals simp [credit,slack_nonneg] <;> split <;> simp [slack_nonneg]

private theorem credit_sum {a b p : ℕ} (hab : a ≤ b) :
    (∑ i : V a b p, ∑ j : V a b p, credit hab i j) =
      2*(b:ℤ)*a*(a-1) + 2*a^2*(p+a-b) := by
  have hrow (i : Fin a) :
      (∑ j : Fin a, if i=j then (0:ℤ) else 2*b) = (a-1 : ℤ)*(2*b) := by
    have e (j : Fin a) : (if i=j then (0:ℤ) else 2*b) = 2*b - (if j=i then 2*b else 0) := by
      by_cases h : i=j <;> simp [h,eq_comm]
    simp [e,Finset.sum_sub_distrib,nsmul_eq_mul]; ring
  simp only [Fintype.sum_sum_type, credit, Finset.sum_const_zero, hrow, add_zero, zero_add,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  linear_combination (2*(a:ℤ))*sum_height a

private theorem arithmetic_floor {a b p : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hp : b < p) :
    0 < ((a:ℤ)+b+p-1)*a*b*((b:ℤ)-a-1) +
      2*(b:ℤ)*a*(a-1)+2*(a:ℤ)^2*(p+a-b) := by
  have ha' : (0:ℤ)<a := by omega
  have hb' : (0:ℤ)<b := by omega
  by_cases he : a=b
  · subst b
    have h : (0:ℤ)<p-1 := by omega
    nlinarith [mul_pos (sq_pos_of_pos ha') h]
  · have h1 : 0 ≤ ((a:ℤ)+b+p-1)*a*b*((b:ℤ)-a-1) := by
      apply mul_nonneg _ (by omega)
      exact mul_nonneg (mul_nonneg (by omega) (by positivity)) (by positivity)
    have h2 : 0 ≤ 2*(b:ℤ)*a*(a-1) := mul_nonneg (by positivity) (by omega)
    have h3 : 0 < 2*(a:ℤ)^2*(p+a-b) := mul_pos (by positivity) (by omega)
    linarith

end PendantArmGain

theorem tree_pendant_arm_splice_transmission_gain
    (a b p : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hp : b < p)
    (x : Fin a ⊕ (Fin b ⊕ Fin p) → ℤ)
    (pair : ∀ i : Fin a, x (.inl i) - x (.inr (.inl (i.castLE hab))) =
      2*((b:ℤ)-a)*(i.val+1)) :
    let n : ℤ := a+b+p
    let s : Fin a ⊕ (Fin b ⊕ Fin p) → ℤ := Sum.elim
      (fun i => -2*(b:ℤ)*(i.val+1)) (Sum.elim (fun _ => (a:ℤ)*(p-b-1)) (fun _ => 0))
    let spread (f : Fin a ⊕ (Fin b ⊕ Fin p) → ℤ) := ∑ i, ∑ j, |f i-f j|
    spread x < spread (fun i => x i+s i) + 2*(n-1)*a*b*(p-1) := by
  classical
  let U := PendantArmGain.V a b p
  let s := PendantArmGain.shift a b p
  let w := @PendantArmGain.credit a b p hab
  have hb := PendantArmGain.shift_budget a b p hp
  have hcost := PendantArmGain.spread_slack x s
  have hcredit := PendantArmGain.credit_sum (p := p) hab
  have hbound : (∑ i : U, ∑ j : U, (w i j + w j i)) ≤
      ∑ i, ∑ j, if i=j then 0 else PendantArmGain.slack x s i j := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => PendantArmGain.credits_bound hab hp x pair i j))
  simp only [Finset.sum_add_distrib] at hbound
  rw [Finset.sum_comm (f := fun i j : U => w j i)] at hbound
  change (∑ i : U, ∑ j : U, w i j) = _ at hcredit
  rw [hcredit] at hbound
  have hcard : Fintype.card U = a+b+p := by simp [U,PendantArmGain.V]; omega
  rw [hcard] at hcost
  push_cast at hcost
  change (∑ i, |s i|) = _ at hb
  rw [hb] at hcost
  have hg := PendantArmGain.arithmetic_floor ha hab hp
  change PendantArmGain.spread x < PendantArmGain.spread (fun i => x i+s i) + _
  linarith only [hcost,hbound,hg]
