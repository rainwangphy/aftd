import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricTwoOrbitSign
import AFTD.Kb.Tcs.HypermetricStrictChart

/-!
# hypermetric_two_site_coordinates

Topic: combinatorics   Node: bd1804d16df4

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Step in the two-location reduction of hypermetric_stationary_coordinates.

Let A be hollow symmetric with positive off-diagonals and strictly negative on nonzero zero-sum vectors. Suppose B and X are positive, the columns of L have sum one, AL=X, ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ, Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1 off diagonal and (XᵀL)ⱼₗ/Bⱼₗ=1+δⱼₗ. If the column set splits into two nonempty classes with equal L columns within each class, then L is entrywise nonnegative.
-/

open Finset in
theorem hypermetric_two_site_coordinates {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X L : I → J → ℝ)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i)
    (neg : ∀ v : I → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
      (∑ i, ∑ k, v i * v k * A i k) < 0)
    (mass : ∀ j, ∑ i, L i j = 1)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1)
    (S : Finset J) (u v : J) (hu : u ∈ S) (hv : v ∉ S)
    (left : ∀ l ∈ S, ∀ i, L i l = L i u)
    (right : ∀ l ∉ S, ∀ i, L i l = L i v) :
    ∀ i j, 0 ≤ L i j := by
  classical
  let a := fun i => X i u
  let b := fun i => X i v
  let Y := fun j l => ∑ i, X i j * L i l
  let r := Y u u
  let t := Y u v
  let w := Y v v
  have yval (j l) : Y j l = (if j=l then 2 else 1) * B j l :=
    (div_eq_iff (hb j l).ne').mp (q j l)
  have yp (j l) : 0 < Y j l := by
    rw [yval]
    split <;> exact mul_pos (by norm_num) (hb _ _)
  have ys (j l) : Y j l = Y l j := by
    unfold Y
    simp_rw [← mix,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [asym k i]; ring
  have rp : 0 < r := yp u u
  have tp : 0 < t := yp u v
  have wp : 0 < w := yp v v
  let A' := fun i k => r * A i k / (a i * a k)
  let P := fun i => a i * L i u / r
  let Q := fun i => a i * L i v / t
  let m : ℝ := S.card
  let n : ℝ := (univ \ S).card
  have mp : 0 < m := by
    unfold m
    exact_mod_cast (card_pos.mpr ⟨u,hu⟩ : 0 < S.card)
  have np : 0 < n := by
    unfold n
    exact_mod_cast (card_pos.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩ : 0 < (univ \ S).card)
  have ap (i) : 0 < a i := hx i u
  have bp (i) : 0 < b i := hx i v
  have chart := hypermetric_strict_chart A (fun i => L i u) a r asym neg
    (mass u) (fun i => mix i u) rfl ap rp
  let rho := t^2/(r*w)
  have order : 1 ≤ rho := by
    apply (le_div_iff₀ (mul_pos rp wp)).mpr
    rw [one_mul]
    have z := chart.1 (fun i => L i v)
    have total : (∑ i, ∑ k, L i v * L k v * A i k) = w := by
      unfold w Y
      refine sum_congr rfl fun i _ => ?_
      rw [← mix i v,sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [total] at z
    exact z
  have pa : ∀ i k, i ≠ k → 0 < A' i k := fun i k e =>
    div_pos (mul_pos rp (ha i k e)) (mul_pos (ap _) (ap _))
  have za : ∀ i, A' i i = 0 := by intro i; simp [A',aa]
  have sa : ∀ i k, A' i k = A' k i := by
    intro i k
    unfold A'
    rw [asym i k,mul_comm (a i)]
  have pm : ∑ i, P i = 1 := by
    unfold P
    rw [← sum_div]
    exact div_self rp.ne'
  have am (i) : (∑ k, A' i k * P k) = 1 := by
    calc
      _ = (∑ k, A i k * L k u) / a i := by
        rw [sum_div]
        refine sum_congr rfl fun k _ => ?_
        unfold A' P
        field_simp [rp.ne',(ap i).ne',(ap k).ne']
      _ = 1 := by rw [mix i u]; exact div_self (ap i).ne'
  have splitSum (f : J → ℝ) (fl : ∀ l ∈ S, f l = f u)
      (fr : ∀ l ∉ S, f l = f v) : ∑ l, f l = m * f u + n * f v := by
    rw [← sum_add_sum_compl S f]
    have leftEq : ∑ l ∈ S, f l = ∑ _l ∈ S, f u := sum_congr rfl fl
    have rightEq : ∑ l ∈ Sᶜ, f l = ∑ _l ∈ Sᶜ, f v :=
      sum_congr rfl fun l h => fr l (mem_compl.mp h)
    rw [leftEq,rightEq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    simp [m,n,compl_eq_univ_sdiff]
  have expr (i j) : m * (L i u / Y j u) + n * (L i v / Y j v) + L i j / Y j j =
      1 / X i j := by
    let f := fun l => L i l / Y j l
    have same (k l) (e : ∀ i, L i k = L i l) : f k = f l := by simp [f,Y,e]
    have val := splitSum f (fun k h => same k u (left k h))
      (fun k h => same k v (right k h))
    calc
      _ = (∑ l, f l) + f j := by rw [val]
      _ = ∑ l, (f l + if j=l then f l else 0) := by rw [sum_add_distrib]; simp
      _ = ∑ l, L i l / B j l := by
        refine sum_congr rfl fun l _ => ?_
        unfold f
        rw [yval]
        by_cases h : j=l
        · subst l
          simp only [if_true]
          field_simp
          ring
        · simp [h]
      _ = _ := dual i j
  have row (i) : (m+1)*P i + n*Q i = 1 := by
    have z : m*(L i u/r) + n*(L i v/t) + L i u/r = 1/a i := expr i u
    calc
      _ = a i * (m*(L i u/r) + n*(L i v/t) + L i u/r) := by unfold P Q; ring
      _ = 1 := by rw [z]; field_simp [(ap i).ne']
  have other (i) : m*P i + (n+1)*rho*Q i = a i * t / (r*b i) := by
    have z := expr i v
    rw [ys v u] at z
    have av : m*(L i u/t) + n*(L i v/w) + L i v/w = 1/b i := z
    calc
      _ = a i*t/r * (m*(L i u/t) + n*(L i v/w) + L i v/w) := by
        unfold P Q rho
        field_simp [tp.ne',wp.ne',rp.ne']
        ring
      _ = _ := by rw [av]; ring
  have rc (i k) (ne : i ≠ k) :
      A' i k * (m*P k + n*Q k * (m * P i + (n+1)*rho*Q i)) = 1 := by
    have value (j l) (e : ∀ i, L i j = L i l) : L k j / X i j = L k l / X i l := by
      rw [← mix i j,← mix i l]; simp [e]
    have z := p i k ne
    rw [splitSum _ (fun j h => value j u (left j h)) (fun j h => value j v (right j h))] at z
    rw [other i]
    calc
      _ = A i k * (m*(L k u/a i) + n*(L k v/b i)) := by
        unfold A' P Q
        field_simp [rp.ne',tp.ne',(ap i).ne',(ap k).ne',(bp i).ne']
      _ = 1 := z
  have all := hypermetric_two_orbit_sign A' P Q m n rho mp np order pa za sa
    chart.2 pm am row rc
  intro i j
  by_cases e : j ∈ S
  · rw [left j e]
    apply nonneg_of_mul_nonneg_right _ (ap i)
    have z : 0 ≤ a i * L i u / r := (all i).1
    simpa only [zero_mul] using (le_div_iff₀ rp).mp z
  · rw [right j e]
    apply nonneg_of_mul_nonneg_right _ (ap i)
    have z : 0 ≤ a i * L i v / t := (all i).2
    simpa only [zero_mul] using (le_div_iff₀ tp).mp z
