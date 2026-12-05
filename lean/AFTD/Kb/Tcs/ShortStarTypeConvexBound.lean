import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# short_star_type_convex_bound

Topic: combinatorics   Node: b354fc7d938c

Provenance: helper lemma. Finite convexity step for the short-star capacity route to arXiv:2612.00371v1, Conjecture 8.2.

For every finite nonnegative type coupling of total mass one with positive row and column marginals, the edge-and-three-vertex-star exponential series is at least exp(X+Y) plus half the sum of exp(X+2Y) and exp(2X+Y), where X and Y are the marginal weighted means of the row and column log variables.
-/

namespace ShortStarTypes
open Finset

noncomputable def left {I J : Type*} [Fintype J] (P : I → J → ℝ) (i : I) : ℝ := ∑ j, P i j
noncomputable def right {I J : Type*} [Fintype I] (P : I → J → ℝ) (j : J) : ℝ := ∑ i, P i j
noncomputable def xmean {I J : Type*} [Fintype I] [Fintype J] (P : I → J → ℝ) (x : I → ℝ) : ℝ := ∑ i, left P i * x i
noncomputable def ymean {I J : Type*} [Fintype I] [Fintype J] (P : I → J → ℝ) (y : J → ℝ) : ℝ := ∑ j, right P j * y j
noncomputable def phi {I J : Type*} [Fintype I] [Fintype J] (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  (∑ i, ∑ j, P i j * Real.exp (x i + y j)) +
  (1/2:ℝ) * (∑ i, ∑ j, ∑ k, (P i j * P i k / left P i) * Real.exp (x i + y j + y k)) +
  (1/2:ℝ) * (∑ j, ∑ i, ∑ k, (P i j * P k j / right P j) * Real.exp (x i + x k + y j))
end ShortStarTypes

open ShortStarTypes
open Finset

lemma short_star_type_jensen_bound_jensen_exp {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    Real.exp (∑ a, w a * f a) ≤ ∑ a, w a * Real.exp (f a) := by
  have h := ConvexOn.map_sum_le convexOn_exp (t := univ) (w := w) (p := f)
  simp only [Set.mem_univ, implies_true, forall_const] at h
  have h0 : ∀ i ∈ univ, 0 ≤ w i := fun i _ => hw0 i
  have h1 : ∑ i ∈ univ, w i = 1 := hw1
  have key := h h0 h1
  simp only [smul_eq_mul] at key
  exact key

lemma short_star_type_jensen_bound_term1_mean {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    (∑ p : I × J, P p.1 p.2 * (x p.1 + y p.2)) = xmean P x + ymean P y := by
  have h := Fintype.sum_prod_type' (fun i j => P i j * (x i + y j))
  rw [h]
  simp only [mul_add]
  simp_rw [sum_add_distrib]
  congr 1
  · unfold xmean left
    apply sum_congr rfl
    intro i _
    rw [← sum_mul]
  · unfold ymean right
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul]

lemma short_star_type_jensen_bound_term1_bound {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hP : ∀ i j, 0 ≤ P i j)
    (htotal : ∑ i, ShortStarTypes.left P i = 1) :
    Real.exp (xmean P x + ymean P y) ≤ ∑ i, ∑ j, P i j * Real.exp (x i + y j) := by
  have hw0 : ∀ p : I × J, 0 ≤ P p.1 p.2 := fun p => hP p.1 p.2
  have hw1 : (∑ p : I × J, P p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type' P]
    exact htotal
  have j := short_star_type_jensen_bound_jensen_exp (fun p : I × J => P p.1 p.2) (fun p => x p.1 + y p.2) hw0 hw1
  rw [short_star_type_jensen_bound_term1_mean P x y] at j
  rw [Fintype.sum_prod_type' (fun i j => P i j * Real.exp (x i + y j))] at j
  exact j

lemma short_star_type_jensen_bound_sum_triple {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ p : α × (β × γ), f p.1 p.2.1 p.2.2) = ∑ a, ∑ b, ∑ c, f a b c := by
  have h1 : (∑ p : α × (β × γ), f p.1 p.2.1 p.2.2) = ∑ a, ∑ jk : β × γ, f a jk.1 jk.2 :=
    Fintype.sum_prod_type' (fun a (jk : β × γ) => f a jk.1 jk.2)
  rw [h1]
  apply sum_congr rfl
  intro a _
  exact Fintype.sum_prod_type' (fun b c => f a b c)

lemma short_star_type_jensen_bound_term2_mass {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ)
    (hleft : ∀ i, 0 < left P i)
    (htotal : ∑ i, left P i = 1) :
    (∑ p : I × (J × J), (P p.1 p.2.1 * P p.1 p.2.2 / left P p.1)) = 1 := by
  rw [short_star_type_jensen_bound_sum_triple (fun i j k => P i j * P i k / left P i)]
  have h1 : ∀ i, (∑ j, ∑ k, P i j * P i k / left P i) = left P i := by
    intro i
    have hne : left P i ≠ 0 := (hleft i).ne'
    have h2 : ∀ j, (∑ k, P i j * P i k / left P i) = P i j := by
      intro j
      have : (∑ k, P i j * P i k / left P i) = (P i j / left P i) * ∑ k, P i k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      rw [this]
      change (P i j / left P i) * left P i = P i j
      exact div_mul_cancel₀ (P i j) hne
    simp_rw [h2]
    rfl
  simp_rw [h1]
  exact htotal

lemma short_star_type_jensen_bound_term2_part1 {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ)
    (hleft : ∀ i, 0 < left P i) :
    (∑ i, ∑ j, ∑ k, (P i j * P i k / left P i) * x i) = xmean P x := by
  have h1 : ∀ i, (∑ j, ∑ k, (P i j * P i k / left P i) * x i) = left P i * x i := by
    intro i
    have hne : left P i ≠ 0 := (hleft i).ne'
    simp_rw [← sum_mul]
    have h3 : ∀ j, (∑ k, P i j * P i k / left P i) = P i j := by
      intro j
      have : (∑ k, P i j * P i k / left P i) = (P i j / left P i) * ∑ k, P i k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      rw [this]
      change (P i j / left P i) * left P i = P i j
      exact div_mul_cancel₀ (P i j) hne
    simp_rw [h3]
    rfl
  simp_rw [h1]
  rfl

lemma short_star_type_jensen_bound_term2_part2 {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (y : J → ℝ)
    (hleft : ∀ i, 0 < left P i) :
    (∑ i, ∑ j, ∑ k, (P i j * P i k / left P i) * y j) = ymean P y := by
  have h1 : ∀ i j, (∑ k, (P i j * P i k / left P i) * y j) = P i j * y j := by
    intro i j
    have hne : left P i ≠ 0 := (hleft i).ne'
    have : (∑ k, (P i j * P i k / left P i) * y j) = ((P i j * y j) / left P i) * ∑ k, P i k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [this]
    change ((P i j * y j) / left P i) * left P i = P i j * y j
    exact div_mul_cancel₀ (P i j * y j) hne
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  rfl

lemma short_star_type_jensen_bound_term2_part3 {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (y : J → ℝ)
    (hleft : ∀ i, 0 < left P i) :
    (∑ i, ∑ j, ∑ k, (P i j * P i k / left P i) * y k) = ymean P y := by
  have hcomm : ∀ i, (∑ j, ∑ k, (P i j * P i k / left P i) * y k) =
      ∑ k, ∑ j, (P i k * P i j / left P i) * y k := by
    intro i
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hcomm]
  have h1 : ∀ i k, (∑ j, (P i k * P i j / left P i) * y k) = P i k * y k := by
    intro i k
    have hne : left P i ≠ 0 := (hleft i).ne'
    have : (∑ j, (P i k * P i j / left P i) * y k) = ((P i k * y k) / left P i) * ∑ j, P i j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [this]
    change ((P i k * y k) / left P i) * left P i = P i k * y k
    exact div_mul_cancel₀ (P i k * y k) hne
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul]
  rfl

lemma short_star_type_jensen_bound_term2_mean {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hleft : ∀ i, 0 < left P i) :
    (∑ p : I × (J × J), (P p.1 p.2.1 * P p.1 p.2.2 / left P p.1) * (x p.1 + y p.2.1 + y p.2.2)) =
      xmean P x + 2 * ymean P y := by
  rw [short_star_type_jensen_bound_sum_triple (fun i j k => (P i j * P i k / left P i) * (x i + y j + y k))]
  have hdistrib : ∀ i j k,
      (P i j * P i k / left P i) * (x i + y j + y k) =
      (P i j * P i k / left P i) * x i + (P i j * P i k / left P i) * y j + (P i j * P i k / left P i) * y k := by
    intro i j k
    ring
  simp_rw [hdistrib]
  simp_rw [sum_add_distrib]
  rw [short_star_type_jensen_bound_term2_part1 P x hleft,
      short_star_type_jensen_bound_term2_part2 P y hleft,
      short_star_type_jensen_bound_term2_part3 P y hleft]
  ring

lemma short_star_type_jensen_bound_term2_bound {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hP : ∀ i j, 0 ≤ P i j)
    (hleft : ∀ i, 0 < left P i)
    (htotal : ∑ i, left P i = 1) :
    Real.exp (xmean P x + 2 * ymean P y) ≤
      ∑ i, ∑ j, ∑ k, (P i j * P i k / left P i) * Real.exp (x i + y j + y k) := by
  have hw0 : ∀ p : I × (J × J), 0 ≤ P p.1 p.2.1 * P p.1 p.2.2 / left P p.1 := by
    intro p
    apply div_nonneg
    · exact mul_nonneg (hP p.1 p.2.1) (hP p.1 p.2.2)
    · exact le_of_lt (hleft p.1)
  have hw1 : (∑ p : I × (J × J), P p.1 p.2.1 * P p.1 p.2.2 / left P p.1) = 1 :=
    short_star_type_jensen_bound_term2_mass P hleft htotal
  have j := short_star_type_jensen_bound_jensen_exp
              (fun p : I × (J × J) => P p.1 p.2.1 * P p.1 p.2.2 / left P p.1)
              (fun p => x p.1 + y p.2.1 + y p.2.2) hw0 hw1
  rw [short_star_type_jensen_bound_term2_mean P x y hleft] at j
  rw [short_star_type_jensen_bound_sum_triple (fun i j k => (P i j * P i k / left P i) * Real.exp (x i + y j + y k))] at j
  exact j

lemma short_star_type_jensen_bound_term3_bound {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hP : ∀ i j, 0 ≤ P i j)
    (hright : ∀ j, 0 < right P j)
    (htotal : ∑ i, left P i = 1) :
    Real.exp (2 * xmean P x + ymean P y) ≤
      ∑ j, ∑ i, ∑ k, (P i j * P k j / right P j) * Real.exp (x i + x k + y j) := by
  have htot' : (∑ j, left (fun j i => P i j) j) = 1 := by
    change (∑ j, ∑ i, P i j) = 1
    rw [sum_comm]
    exact htotal
  have b := short_star_type_jensen_bound_term2_bound (fun j i => P i j) y x (fun j i => hP i j) hright htot'
  have heq_lhs : xmean (fun j i => P i j) y + 2 * ymean (fun j i => P i j) x =
      2 * xmean P x + ymean P y := by
    change ymean P y + 2 * xmean P x = 2 * xmean P x + ymean P y
    ring
  rw [heq_lhs] at b
  have heq_rhs : (∑ j, ∑ i, ∑ k,
      ((fun j i => P i j) j i * (fun j i => P i j) j k / left (fun j i => P i j) j) *
        Real.exp (y j + x i + x k)) =
      ∑ j, ∑ i, ∑ k, (P i j * P k j / right P j) * Real.exp (x i + x k + y j) := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    have : y j + x i + x k = x i + x k + y j := by ring
    rw [this]
    rfl
  rw [heq_rhs] at b
  exact b

theorem short_star_type_convex_bound {I J : Type*} [Fintype I] [Fintype J]
    (P : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hP : ∀ i j, 0 ≤ P i j)
    (hleft : ∀ i, 0 < ShortStarTypes.left P i)
    (hright : ∀ j, 0 < ShortStarTypes.right P j)
    (htotal : ∑ i, ShortStarTypes.left P i = 1) :
    Real.exp (ShortStarTypes.xmean P x + ShortStarTypes.ymean P y) +
      (Real.exp (ShortStarTypes.xmean P x + 2*ShortStarTypes.ymean P y) +
       Real.exp (2*ShortStarTypes.xmean P x + ShortStarTypes.ymean P y))/2 ≤
      ShortStarTypes.phi P x y := by
  have t1 := short_star_type_jensen_bound_term1_bound P x y hP htotal
  have t2 := short_star_type_jensen_bound_term2_bound P x y hP hleft htotal
  have t3 := short_star_type_jensen_bound_term3_bound P x y hP hright htotal
  unfold phi
  have hcomb : Real.exp (xmean P x + 2 * ymean P y) / 2 +
      Real.exp (2 * xmean P x + ymean P y) / 2 ≤
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, (P i j * P i k / left P i) * Real.exp (x i + y j + y k)) +
      (1 / 2 : ℝ) * (∑ j, ∑ i, ∑ k, (P i j * P k j / right P j) * Real.exp (x i + x k + y j)) := by
    linarith
  have h2 : (Real.exp (xmean P x + 2 * ymean P y) + Real.exp (2 * xmean P x + ymean P y)) / 2 =
      Real.exp (xmean P x + 2 * ymean P y) / 2 + Real.exp (2 * xmean P x + ymean P y) / 2 := by ring
  rw [h2]
  linarith
