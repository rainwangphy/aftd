import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStochasticSign
import AFTD.Kb.Tcs.HypermetricStationaryTransfer

/-!
# hypermetric_stationary_overlap

Topic: combinatorics   Node: 2a804180e81e

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let A be symmetric hollow, B symmetric positive entrywise, X positive entrywise and L real. Suppose AL=X, ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ, Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1 off the diagonal, and ∑ᵢ XᵢⱼLᵢₗ=(1+δⱼₗ)Bⱼₗ. For any b put dₗ=(1+δₗᵦ)Bᵦₗ, aᵢₖ=Aᵢₖdᵦ/(XᵢᵦXₖᵦ), xₖₗ=Xₖₗdᵦ/(Xₖᵦdₗ), vᵢₗ=LᵢₗXᵢᵦ/dₗ, and Rᵢₖ=∑ₗ vᵢₗ(xₖₗ−aᵢₖ)²/xₖₗ. If R is entrywise nonnegative and each pair of columns shares a row with both entries positive, column b of L is nonnegative.
-/

open Finset in
theorem hypermetric_stationary_overlap {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X L : I → J → ℝ)
    (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i) (bsym : ∀ j l, B j l = B l j)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1)
    (b : J) :
    let d := fun l => (if l = b then 2 else 1) * B b l
    let a := fun i k => A i k * d b / (X i b * X k b)
    let x := fun i l => X i l * d b / (X i b * d l)
    let v := fun i l => L i l * X i b / d l
    let R := fun i k => ∑ l, v i l * ((x k l - a i k)^2 / x k l)
    (∀ i k, 0 ≤ R i k) → (∀ k t, ∃ i, 0 < R i k ∧ 0 < R i t) →
    ∀ i, 0 ≤ L i b := by
  intro d a x v R pos common
  have hd (l) : 0 < d l := by unfold d; split <;> exact mul_pos (by norm_num) (hb _ _)
  have ax (i k) : a i k = a k i := by unfold a; rw [asym i k,mul_comm (X i b)]
  have ad (i) : a i i = 0 := by simp [a,aa]
  have xp (i l) : 0 < x i l := div_pos (mul_pos (hx _ _) (hd _)) (mul_pos (hx _ _) (hd _))
  have base (k) : x k b = 1 := div_self (mul_pos (hx _ _) (hd _)).ne'
  have dn (l) : (∑ i, X i b * L i l) = d l := by
    have h := (div_eq_iff (hb b l).ne').mp (q b l)
    simpa only [d,eq_comm (a:=b) (b:=l)] using h
  have dm (l) : (∑ i, X i l * L i b) = d l := by
    have h := (div_eq_iff (hb l b).ne').mp (q l b)
    rw [bsym l b] at h
    exact h
  have mass (l) : ∑ i, v i l = 1 := by
    simp only [v,fun i => mul_comm (L i l) (X i b),← sum_div,dn,div_self (hd l).ne']
  have rows (i) : ∑ l, v i l = 1 - v i b := by
    have f (l) : v i l = X i b * (L i l / B b l) - (if l = b then v i b else 0) := by
      have h := hx i b
      have t := hb b l
      by_cases e : l = b
      · subst l
        simp only [v,d,if_true]
        field_simp
        ring
      simp only [v,d,if_neg e,one_mul,sub_zero]
      ring
    rw [sum_congr (s₁:=univ) rfl (fun l _ => f l)]
    rw [sum_sub_distrib,← mul_sum,dual]
    simp [one_div,(hx i b).ne']
  have am (k l) : ∑ i, a k i * v i l = x k l := by
    have f (i) : a k i * v i l = d b / (X k b * d l) * (A k i * L i l) := by
      have := hx i b
      unfold a v
      field_simp
      <;> ring
    simp_rw [f]
    rw [← mul_sum,mix]
    unfold x
    ring
  have mean (l) : ∑ i, x i l * v i b = 1 := by
    have f (i) : x i l * v i b = X i l * L i b / d l := by
      have := hx i b
      have t := hd b
      unfold x v
      field_simp
      <;> ring
    simp_rw [f]
    rw [← sum_div,dm,div_self (hd l).ne']
  have ap (k i) (hne : k ≠ i) : a k i * (∑ l, v i l / x k l) = 1 := by
    have f (l) : v i l / x k l = X k b * X i b / d b * (L i l / X k l) := by
      have := hd l
      unfold v x
      field_simp
      <;> ring
    simp_rw [f]
    rw [← mul_sum,← mul_assoc]
    have h : a k i * (X k b * X i b / d b) = A k i := by
      have := hd b
      have t := hx k b
      have u := hx i b
      unfold a
      field_simp
    rw [h,p k i hne]
  have h := hypermetric_stationary_transfer a x v b ad ax xp mass rows am base mean ap
  have cert := hypermetric_stochastic_sign R (fun i => v i b) h.1 (mass b) h.2 pos common
  intro i
  have u := cert i
  by_contra! t
  exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos t (hx i b)) (hd b)).not_ge u
