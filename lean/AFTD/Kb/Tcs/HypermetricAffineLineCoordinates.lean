import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStrictChart
import AFTD.Kb.Tcs.HypermetricAxisEquilibrium
import AFTD.Kb.Tcs.HypermetricAxisCross
import AFTD.Kb.Tcs.HypermetricAxisTwoLevels
import AFTD.Kb.Tcs.HypermetricTwoLatitudeSign
import AFTD.Kb.Tcs.HypermetricTwoSiteCoordinates
import AFTD.Kb.Tcs.HypermetricBarycentricBound

/-!
# hypermetric_affine_line_coordinates

Topic: combinatorics   Node: e74d7f4345b0

Provenance: original. Related work: OP-4383, arXiv:2612.38194 §4 and Conjecture 1.6. Conditional upper bound for the stationary equations with an affine line of negative columns. The positive block may have full rank.

Let I and J be finite index sets with |I|=|J|+1. Let A be a symmetric real array on I with zero diagonal, strictly positive off diagonal and strictly negative quadratic form on nonzero zero-sum vectors. Let B be symmetric positive entrywise on J, and take real X,L on I × J with X positive entrywise. Assume the columns of L sum to 1, AL=X, ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ, Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1 for i≠k, and (XᵀL)ⱼₗ/Bⱼₗ=1+δⱼₗ. Suppose there exist u,v in J such that every column of L is an affine combination of its u and v columns. Then every Lᵢⱼ is nonnegative and ∑ᵢ≠ₖ log Aᵢₖ + ∑ⱼₗ (1+δⱼₗ) log Bⱼₗ ≤ 2∑ᵢⱼ log Xᵢⱼ, with ordered sums.
-/

open Finset
set_option maxHeartbeats 1400000

private lemma hma_centered_line {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X L : I → J → ℝ)
    (card : Fintype.card I = Fintype.card J + 1)
    (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i)
    (neg : ∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * A i k) < 0)
    (mass : ∀ j, ∑ i, L i j = 1)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1)
    (u v w : J) (base : ∀ i, X i u = 1)
    (uv : ¬ ∀ i, L i u = L i v) (uw : ¬ ∀ i, L i u = L i w)
    (vw : ¬ ∀ i, L i v = L i w)
    (line : ∀ j, ∃ c : ℝ, ∀ i, L i j = L i u + c * (L i v - L i u)) :
    ∀ i j, 0 ≤ L i j := by
  classical
  choose c lc using line
  let P := fun i => L i u
  let Q := fun i => L i v
  let g := fun i => 1 - X i v
  let r := 1 - ∑ i, X i v * Q i
  have chart := (hypermetric_strict_chart A P (fun _ => 1) 1 asym neg (mass u)
    (fun i => (mix i u).trans (base i)) (by simpa only [P,one_mul] using mass u)
    (fun _ => zero_lt_one) zero_lt_one).1
  have qf : (∑ i, ∑ k, Q i * Q k * A i k) = ∑ i, X i v * Q i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← mix,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    unfold Q; ring
  have gb (i : I) : g i ^ 2 ≤ r := by
    let e := fun k => if k = i then g i else 0
    have cross : (∑ k, ∑ l, e k * Q l * A k l) = g i * X i v := by
      simp only [e,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
      rw [← mix,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold Q; ring
    have cross' : (∑ k, ∑ l, Q k * e l * A k l) = g i * X i v := by
      rw [sum_comm,← cross]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_comm (Q l),asym l k]
    have zero : (∑ k, ∑ l, e k * e l * A k l) = 0 := by simp [e,ite_mul,mul_ite,aa]
    have hh := chart (fun k => Q k - e k)
    simp only [sub_mul,mul_sub,sum_sub_distrib,qf,cross,cross',zero,one_mul] at hh
    rw [show (∑ k, Q k) = 1 from mass v,show (∑ k, e k) = g i by simp [e]] at hh
    unfold g at hh
    unfold g r
    linarith
  have rp : 0 < r := by
    by_contra! bad
    have ge (i) : g i = 0 := sq_eq_zero_iff.mp (le_antisymm ((gb i).trans bad) (sq_nonneg _))
    have ne : (fun i => L i u - L i v) ≠ 0 := by
      intro h
      exact uv fun i => sub_eq_zero.mp (congrFun h i)
    have h := neg _ ne (by rw [sum_sub_distrib,mass,mass,sub_self])
    apply h.not_ge
    apply le_of_eq
    symm
    refine sum_eq_zero fun i _ => ?_
    simp_rw [mul_assoc,← mul_sum]
    have z : (∑ k, (L k u - L k v) * A i k) = g i := by
      simp_rw [fun k => mul_comm (L k u - L k v),mul_sub,sum_sub_distrib,mix,base]
      rfl
    rw [z,ge,mul_zero]
  let d := Real.sqrt r
  have dp : 0 < d := Real.sqrt_pos.mpr rp
  have ds : d ^ 2 = r := Real.sq_sqrt rp.le
  let a := fun i => g i / d
  let t := fun j => c j * d
  let U := fun i => (Q i - P i) / d
  have range (i) : -1 ≤ a i ∧ a i ≤ 1 := by
    have b := gb i
    rw [← ds] at b
    exact ⟨(le_div_iff₀ dp).mpr (by nlinarith), (div_le_iff₀ dp).mpr (by nlinarith)⟩
  have expL (i j) : L i j = P i + t j * U i := by
    rw [lc j i]
    unfold U P Q t
    field_simp
  have diff (j l) (h : ¬∀ i, L i j = L i l) : t j ≠ t l := by
    intro e; exact h fun i => by rw [expL i j,expL i l,e]
  have tu := diff _ _ uv
  have tv := diff _ _ uw
  have tw := diff _ _ vw
  have xm (i j) : X i j = 1 - a i * t j := by
    have k : X i j = X i u + c j * (X i v - X i u) := by
      simp only [← mix,← sum_sub_distrib,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [lc j l]; ring
    rw [k,base]
    unfold a g t
    field_simp
    <;> ring
  have cent (j) : ∑ i, a i * L i j = t j := by
    have y : ∑ i, X i v * L i u = 1 := by
      simp_rw [← mix,sum_mul]
      rw [sum_comm]
      calc
        _ = ∑ k, X k u * L k v := by
          refine sum_congr rfl fun k _ => ?_
          rw [← mix,sum_mul]
          exact sum_congr rfl fun i _ => by rw [asym i k]; ring
        _ = 1 := by simp [base,mass]
    have z : (∑ i, X i v * L i j) = 1 - c j * r := by
      calc
        _ = (∑ i, X i v * L i u) + c j * ((∑ i, X i v * Q i) - ∑ i, X i v * L i u) := by
          rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [lc j i]; unfold Q; ring
        _ = _ := by rw [y]; unfold r; ring
    simp only [a,g,div_mul_eq_mul_div,sub_mul,one_mul,← sum_div,sum_sub_distrib,mass,z]
    apply (div_eq_iff dp.ne').mpr
    unfold t
    rw [← ds]
    ring
  have yb (j l) : 1 - t j * t l = (if j=l then 2 else 1)*B j l := by
    rw [← (div_eq_iff (hb j l).ne').mp (q j l)]
    simp_rw [xm,sub_mul,one_mul,sum_sub_distrib,mass]
    rw [← cent l,mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  have inside (j) : -1 < t j ∧ t j < 1 := by
    have a0 := yb j j
    rw [if_pos rfl] at a0
    constructor <;> nlinarith [hb j j]
  have dual' (i j) : ∑ l, L i l * ((if j=l then 2 else 1)/(1-t j*t l)) = 1/(1-a i*t j) := by
    rw [← xm,← dual]
    refine sum_congr rfl fun l _ => ?_
    rw [yb]
    split <;> field_simp
  have p' : ∀ i k, i ≠ k → A i k * (∑ j, L k j/(1-a i*t j)) = 1 := by
    simp_rw [← xm]; exact p
  have mix' (i j) := (mix i j).trans (xm i j)
  have same := hypermetric_axis_cross_row_eq A a t L mix' p' aa asym
  have ca (i j) : ∑ l, (P i + t l * U i)*(B j l)⁻¹ = 1/(1-a i*t j) := by
    simp_rw [← expL,← div_eq_mul_inv,← xm]
    exact dual i j
  have level := hypermetric_axis_two_levels a t P U (fun j l => (B j l)⁻¹)
    (fun i j => (xm i j) ▸ hx i j) ca u v w tu tv tw
  have cp := hypermetric_axis_cross A a t L mass cent mix' p' aa asym u v tu level
  have eq := hypermetric_axis_equilibrium a t L mass cent dual' cp
  obtain ⟨i,k,lt⟩ : ∃ i k, a i < a k := by
    by_contra! bad
    obtain ⟨i,_⟩ := not_forall.mp uv
    have z (l) : t l = a i := by
      rw [← cent]
      calc
        _ = ∑ k, a i * L k l := sum_congr rfl fun k _ => by rw [le_antisymm (bad i k) (bad k i)]
        _ = a i := by rw [← mul_sum,mass,mul_one]
    exact tu ((z u).trans (z v).symm)
  exact hypermetric_two_latitude_sign a t L card (a i) (a k) (range i).1 lt (range k).2
    (level i k lt.ne) inside mass cent same eq

open Finset in
theorem hypermetric_affine_line_coordinates {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X L : I → J → ℝ)
    (card : Fintype.card I = Fintype.card J + 1)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i)
    (bsym : ∀ j l, B j l = B l j)
    (neg : ∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * A i k) < 0)
    (mass : ∀ j, ∑ i, L i j = 1)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1)
    (u v : J)
    (line : ∀ j, ∃ c : ℝ, ∀ i, L i j = L i u + c * (L i v - L i u)) :
    (∀ i j, 0 ≤ L i j) ∧
    (∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) +
      (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) ≤
      2 * ∑ i, ∑ j, Real.log (X i j) := by
  suffices h : ∀ i j, 0 ≤ L i j from
    ⟨h,hypermetric_barycentric_bound A B X ha hb hx aa asym bsym L h mix dual p q⟩
  classical
  by_cases eq : ∀ i, L i u = L i v
  · intro i j
    have same (k) : L i k = L i u := by
      obtain ⟨c,h⟩ := line k
      simpa only [← eq,sub_self,mul_zero,add_zero] using h i
    by_contra! bad
    have he := dual i u
    rw [same] at bad
    have nn : (∑ l, L i l / B u l) ≤ 0 :=
      sum_nonpos fun l _ => div_nonpos_of_nonpos_of_nonneg ((same l).trans_le bad.le) (hb u l).le
    exact (one_div_pos.mpr (hx i u)).not_ge (he ▸ nn)
  by_cases two : ∀ j, (∀ i, L i j = L i u) ∨ (∀ i, L i j = L i v)
  · let S := univ.filter (fun j => ∀ i, L i j = L i u)
    have mem (l) : l ∈ S ↔ ∀ i, L i l = L i u := by simp [S]
    exact hypermetric_two_site_coordinates A B X L ha hb hx aa asym neg mass mix dual p q S u v
      ((mem u).mpr fun _ => rfl) (fun e => eq fun i => ((mem v).mp e i).symm)
      (fun l hl => (mem l).mp hl) (fun l hl => (two l).resolve_left (mt (mem l).mpr hl))
  obtain ⟨w,nw⟩ := not_forall.mp two
  let a := fun i => X i u
  let b := fun j => ∑ i, a i * L i j
  let r := b u
  have ap (i) : 0 < a i := hx i u
  have bp (j) : 0 < b j := by
    have h : b j = (if u=j then 2 else 1) * B u j := (div_eq_iff (hb u j).ne').mp (q u j)
    rw [h]; split <;> exact mul_pos (by norm_num) (hb u j)
  have rp : 0 < r := bp u
  let D := fun i k => r * A i k / (a i * a k)
  let E := fun j l => r * B j l / (b j * b l)
  let Z := fun i j => r * X i j / (a i * b j)
  let M := fun i j => a i * L i j / b j
  have cmp (j l) (h : ∀ i, M i j = M i l) : ∀ i, L i j = L i l := by
    have f (i) : L i j / b j = L i l / b l := by
      apply mul_left_cancel₀ (ap i).ne'
      rw [← mul_div_assoc,← mul_div_assoc]
      exact h i
    have g : (∑ i, L i j / b j) = ∑ i, L i l / b l := sum_congr rfl fun i _ => f i
    rw [← sum_div,← sum_div,mass,mass,one_div,one_div,inv_inj] at g
    intro i
    have e := f i
    rw [g] at e
    exact (div_left_inj' (bp l).ne').mp e
  have chart := hypermetric_strict_chart A (fun i => L i u) a r asym neg
    (mass u) (fun i => mix i u) rfl ap rp
  have eb (j l) : 0 < E j l := div_pos (mul_pos rp (hb j l)) (mul_pos (bp j) (bp l))
  have zc (i j) : 0 < Z i j := div_pos (mul_pos rp (hx i j)) (mul_pos (ap i) (bp j))
  have zd (i) : D i i = 0 := by simp [D,aa]
  have ds (i k) : D i k = D k i := by unfold D; rw [asym i k,mul_comm (a i)]
  have ms (j) : ∑ i, M i j = 1 := by
    unfold M; rw [← sum_div]; exact div_self (bp j).ne'
  have mx (i j) : ∑ k, D i k * M k j = Z i j := by
    unfold D M Z
    rw [← mix,mul_sum,sum_div]
    refine sum_congr rfl fun k _ => ?_
    field_simp [(ap i).ne',(ap k).ne',(bp j).ne']
  have dd (i j) : ∑ l, M i l / E j l = 1 / Z i j := by
    calc
      _ = a i * b j / r * ∑ l, L i l / B j l := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        unfold M E
        field_simp [(bp l).ne',(bp j).ne',rp.ne',(hb j l).ne']
      _ = _ := by rw [dual]; unfold Z; field_simp
  have pp (i k) (ne : i ≠ k) : D i k * (∑ j, M k j / Z i j) = 1 := by
    rw [← p i k ne,mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold M Z D
    field_simp [(ap i).ne',(ap k).ne',(bp j).ne',rp.ne',(hx i j).ne']
  have qq (j l) : (∑ i, Z i j * M i l) / E j l = if j=l then 2 else 1 := by
    rw [← q j l,sum_div,sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold Z M E
    field_simp [(ap i).ne',(bp j).ne',(bp l).ne',rp.ne',(hb j l).ne']
  have bs (i) : Z i u = 1 := by
    change (r * a i / (a i * r)) = 1
    field_simp [(ap i).ne']
  have ml (j) : ∃ c : ℝ, ∀ i, M i j = M i u + c * (M i v - M i u) := by
    obtain ⟨c,h⟩ := line j
    have e : b j = b u + c * (b v - b u) := by
      unfold b
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [h i]; ring
    refine ⟨c * b v / b j,fun i => ?_⟩
    unfold M
    rw [h i]
    field_simp [(bp j).ne',(bp u).ne',(bp v).ne']
    rw [e]
    ring
  have ge := hma_centered_line D E Z M card eb zc zd ds chart.2 ms mx dd pp qq u v w bs
    (fun e => eq (cmp u v e)) (fun e => nw (.inl fun i => (cmp u w e i).symm))
    (fun e => nw (.inr fun i => (cmp v w e i).symm)) ml
  intro i j
  have ok : 0 ≤ a i * L i j := by simpa only [zero_mul] using (le_div_iff₀ (bp j)).mp (ge i j)
  exact nonneg_of_mul_nonneg_right ok (ap i)
