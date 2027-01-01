import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# ulam_coupling_expansion

Topic: combinatorics   Node: 155bfc57a134

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Proposed extension to t ≥ n^ε, state/campaigns/ulam_anticode_conjecture/coupling.md, Sections 3 and 8. Compare arXiv:1409.3665 for correlation and hypercontractivity under successive couplings.

Let L be a coupling of finite probability vectors p,q. Every positive atom is at least 1/H² with H≥1. For 1<s<2 suppose the maximal correlation is at most ρ with 0≤ρ≤(s−1)H^(2(s−2)), in the sense of the squared moment inequality for centered real functions. In the k-fold product, if every pair from E and the complement of Z has some coordinate of zero coupling weight, then the q-product mass of Z is at least the p-product mass of E to the power s−1.
-/

set_option maxHeartbeats 1200000
section

namespace UHyper
open Finset

private lemma support_line {S : Set ℝ} {f : ℝ → ℝ} {x y d : ℝ}
    (cv : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f d y) :
    f y + d * (x-y) ≤ f x := by
  rcases lt_trichotomy x y with lt | eq | gt
  · have bound := cv.slope_le_of_hasDerivAt hx hy lt hd
    rw [slope_def_field] at bound
    linarith only [(div_le_iff₀ (sub_pos.mpr lt)).mp bound]
  · simp [eq]
  · have bound := cv.le_slope_of_hasDerivAt hy hx gt hd
    rw [slope_def_field] at bound
    linarith only [(le_div_iff₀ (sub_pos.mpr gt)).mp bound]

/-- Subtract the quadratic with the least curvature on the interval. -/
lemma curvature {s H x y : ℝ} (lo : 1 < s) (hi : s < 2) (_hp : 0 < H)
    (xp : 0 ≤ x) (xh : x ≤ H) (yp : 0 < y) (yh : y ≤ H) :
    y^s + s*y^(s-1)*(x-y) + (s*(s-1)/2)*H^(s-2)*(x-y)^2 ≤ x^s := by
  let c := (s*(s-1)/2)*H^(s-2)
  let f (z : ℝ) := z^s - c*z^2
  let g (z : ℝ) := s*z^(s-1) - c*2*z
  let h (z : ℝ) := s*((s-1)*z^(s-1-1)) - c*2
  have df (z : ℝ) : HasDerivAt f (g z) z := by
    have sq : HasDerivAt (fun u : ℝ => c*u^2) (c*2*z) z := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 z).const_mul c
    exact (Real.hasDerivAt_rpow_const (x := z) (p := s) (Or.inr lo.le)).fun_sub sq
  have dg (z : ℝ) (hz : 0 < z) : HasDerivAt g (h z) z := by
    have dp := Real.hasDerivAt_rpow_const (x := z) (p := s-1) (Or.inl hz.ne')
    exact (dp.const_mul s).fun_sub (hasDerivAt_const_mul (x := z) (c*2))
  have cv : ConvexOn ℝ (Set.Icc 0 H) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := g) (f'' := h)
      (fun z _ => (df z).continuousAt.continuousWithinAt)
      (fun z _ => (df z).hasDerivWithinAt) ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      exact (dg z hz.1).hasDerivWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have comp := Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hi.le)
      have pos : 0 ≤ s*(s-1) := mul_nonneg (by linarith) (sub_nonneg.mpr lo.le)
      dsimp only [h]
      rw [show s-1-1 = s-2 by ring]
      apply sub_nonneg.mpr
      calc
        c*2 = s*(s-1)*H^(s-2) := by unfold c; ring
        _ ≤ s*(s-1)*z^(s-2) := mul_le_mul_of_nonneg_left comp pos
        _ = _ := mul_assoc _ _ _
  have line := support_line cv (Set.mem_Icc.mpr ⟨xp,xh⟩)
    (Set.mem_Icc.mpr ⟨yp.le,yh⟩) (df y)
  calc
    _ = f y + g y*(x-y) + c*x^2 := by dsimp only [f,g,c]; ring
    _ ≤ f x + c*x^2 := add_le_add line le_rfl
    _ = x^s := sub_add_cancel _ _

/-- The supporting line for the outer power, evaluated at y raised to s. -/
lemma above {s x y : ℝ} (lo : 1 < s) (hi : s < 2) (xp : 0 ≤ x) (yp : 0 < y) :
    y^2 + (2/s)*y^(2-s)*(x-y^s) ≤ x^(2/s) := by
  have sp : 0 < s := zero_lt_one.trans lo
  have exp : 1 ≤ 2/s := (le_div_iff₀ sp).mpr (by linarith)
  have line := support_line (convexOn_rpow exp) (Set.mem_Ici.mpr xp)
    (Set.mem_Ici.mpr (Real.rpow_nonneg yp.le s))
    (Real.hasDerivAt_rpow_const (x := y^s) (p := 2/s) (Or.inr exp))
  change (y^s)^(2/s) + (2/s)*(y^s)^(2/s-1)*(x-y^s) ≤ x^(2/s) at line
  have cancel : s*(2/s) = 2 := mul_div_cancel₀ _ sp.ne'
  have shift : s*(2/s-1) = 2-s := by rw [mul_sub,cancel,mul_one]
  rw [← Real.rpow_mul yp.le s (2/s),cancel,Real.rpow_two,
    ← Real.rpow_mul yp.le s (2/s-1),shift] at line
  exact line

end UHyper

end

section
namespace UHyper
open Finset

lemma gain {α : Type} [Fintype α] {s H : ℝ} (lo : 1 < s) (hi : s < 2)
    (hp : 1 ≤ H) (p : α → ℝ) (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (atom : ∀ i, 0 < p i → 1 ≤ p i * H^2) (f : α → ℝ) (fn : ∀ i, 0 ≤ f i) :
    (∑ i, p i * f i)^2 + (s-1)*H^(2*(s-2)) *
      ((∑ i, p i * (f i)^2) - (∑ i, p i * f i)^2) ≤
        ((∑ i, p i * (f i)^s)^(1/s))^2 := by
  classical
  let y := ∑ i, p i * f i
  let X := ∑ i, p i * f i ^ s
  let V := (∑ i, p i * (f i)^2) - y^2
  have xn : 0 ≤ X :=
    sum_nonneg fun i _ => mul_nonneg (pn i) (Real.rpow_nonneg (fn i) _)
  have sn : 0 < s := by linarith
  have hh : 0 < H := by linarith
  have h2 : 1 ≤ H^2 := one_le_pow₀ hp
  have yn : 0 ≤ y := sum_nonneg fun i _ => mul_nonneg (pn i) (fn i)
  have small (i : α) (pi : 0 < p i) : f i ≤ H^2*y := by
    have le : p i * f i ≤ y := single_le_sum
      (f := fun j => p j*f j) (fun j _ => mul_nonneg (pn j) (fn j)) (mem_univ i)
    calc
      _ ≤ p i * H^2 * f i := le_mul_of_one_le_left (fn i) (atom i pi)
      _ = H^2*(p i*f i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left le (sq_nonneg _)
  change y^2 + (s-1)*H^(2*(s-2))*V ≤ (X^(1/s))^2
  rcases yn.eq_or_lt with z|yp
  · have v0 : V = 0 := by
      have h : (∑ i, p i * (f i)^2) = 0 := by
        apply sum_eq_zero
        intro i _
        rcases (pn i).eq_or_lt with e|pos
        · rw [← e,zero_mul]
        have val := small i pos
        rw [← z,mul_zero] at val
        rw [le_antisymm val (fn i)]
        ring
      unfold V
      rw [h,← z]
      ring
    rw [v0,← z]
    simpa using sq_nonneg (X^(1/s))
  let c := s*(s-1)/2*(H^2*y)^(s-2)
  have yh := le_mul_of_one_le_left yn h2
  have one (i : α) :
      p i*y^s + (s*y^(s-1))*(p i*f i-p i*y) +
      c*(p i*(f i)^2 - 2*y*(p i*f i) + p i*y^2) ≤ p i*(f i)^s := by
    rcases (pn i).eq_or_lt with e|pos
    · rw [← e]
      simp
    have u := curvature lo hi (yp.trans_le yh) (fn i) (small i pos) yp yh
    exact le_trans (le_of_eq (by unfold c; ring)) (mul_le_mul_of_nonneg_left u pos.le)
  have avg : y^s + c*V ≤ X := by
    have bd := sum_le_sum (s := (univ : Finset α)) (fun i _ => one i)
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,pt,one_mul,← mul_sum,← mul_sum,
      sum_sub_distrib,← sum_mul,pt,one_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,
      ← sum_mul,pt,one_mul] at bd
    exact le_trans (le_of_eq (by unfold V y; ring)) bd
  have eq : (2/s)*y^(2-s)*c = (s-1)*H^(2*(s-2)) := by
    have e : y^(2-s)*y^(s-2) = 1 := by
      rw [← Real.rpow_add yp, show 2-s+(s-2) = 0 by ring,Real.rpow_zero]
    have pow : (H^2)^(s-2) = H^(2*(s-2)) := by
      rw [Real.rpow_mul hh.le, Real.rpow_two]
    unfold c
    rw [Real.mul_rpow (sq_nonneg H) yn, pow]
    calc
      _ = ((2/s)*(s*(s-1)/2)) * H^(2*(s-2)) * (y^(2-s)*y^(s-2)) := by ring
      _ = _ := by rw [e,mul_one]; field_simp
  have mult : 0 ≤ (2/s)*y^(2-s) := by positivity
  calc
    _ = y^2 + (2/s)*y^(2-s)*(c*V) := by rw [← mul_assoc,eq]
    _ ≤ y^2 + (2/s)*y^(2-s)*(X-y^s) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [avg]) mult)
    _ ≤ X^(2/s) := above lo hi xn yp
    _ = _ := by rw [show 2/s = 1/s*2 by ring,Real.rpow_mul xn,Real.rpow_two]

end UHyper

end

section

namespace UHyper
open Finset

def HC {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (L : α → β → ℝ) (s : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), (∀ i, 0 ≤ f i) → (∀ j, 0 ≤ g j) →
    (∑ i, ∑ j, L i j * f i * g j) ≤
      (∑ i, p i * (f i)^s)^(1/s) * (∑ j, q j * (g j)^s)^(1/s)

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

private lemma iterated_mass (p : α → ℝ) (p' : α → γ → ℝ)
    (f : α × γ → ℝ) {s : ℝ} (hs : 0 < s)
    (hp' : ∀ i x, 0 ≤ p' i x) (hf : ∀ z, 0 ≤ f z) :
    (∑ i, p i * ((∑ x, p' i x * f (i,x)^s)^(1/s))^s) =
      ∑ z : α × γ, p z.1 * p' z.1 z.2 * f z ^ s := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have pos : 0 ≤ ∑ x, p' i x * f (i,x)^s :=
    sum_nonneg fun x _ => mul_nonneg (hp' i x) (Real.rpow_nonneg (hf _) _)
  rw [one_div, Real.rpow_inv_rpow pos hs.ne', mul_sum]
  simp only [mul_assoc]

variable {p : α → ℝ} {q : β → ℝ} {L : α → β → ℝ} {s : ℝ}

-- Each marginal kernel depends only on its own history.
lemma tensor {p' : α → γ → ℝ} {q' : β → δ → ℝ}
    {L' : α → β → γ → δ → ℝ}
    (hs : 0 < s) (hL : ∀ i j, 0 ≤ L i j)
    (hp' : ∀ i x, 0 ≤ p' i x) (hq' : ∀ j y, 0 ≤ q' j y)
    (outer : HC p q L s) (inner : ∀ i j, HC (p' i) (q' j) (L' i j) s) :
    HC (fun z : α × γ => p z.1 * p' z.1 z.2)
       (fun z : β × δ => q z.1 * q' z.1 z.2)
       (fun z w => L z.1 w.1 * L' z.1 w.1 z.2 w.2) s := by
  intro f g hf hg
  let F (i : α) := (∑ x, p' i x * f (i,x)^s)^(1/s)
  let G (j : β) := (∑ y, q' j y * g (j,y)^s)^(1/s)
  have hF (i : α) : 0 ≤ F i :=
    Real.rpow_nonneg (sum_nonneg fun x _ =>
      mul_nonneg (hp' i x) (Real.rpow_nonneg (hf _) _)) _
  have hG (j : β) : 0 ≤ G j :=
    Real.rpow_nonneg (sum_nonneg fun y _ =>
      mul_nonneg (hq' j y) (Real.rpow_nonneg (hg _) _)) _
  have left : (∑ i, p i * (F i)^s) =
      ∑ z : α × γ, p z.1 * p' z.1 z.2 * f z ^ s :=
    iterated_mass p p' f hs hp' hf
  have right : (∑ j, q j * (G j)^s) =
      ∑ z : β × δ, q z.1 * q' z.1 z.2 * g z ^ s :=
    iterated_mass q q' g hs hq' hg
  have bound := outer F G hF hG
  rw [left, right] at bound
  refine le_trans ?_ bound
  simp only [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have step := inner i j (fun x => f (i,x)) (fun y => g (j,y))
    (fun x => hf (i,x)) (fun y => hg (j,y))
  simpa only [F, G, mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left step (hL i j)

private lemma indicator_mass [DecidableEq α] (p : α → ℝ) (E : Finset α) (hs : 0 < s) :
    (∑ i, p i * (if i ∈ E then (1 : ℝ) else 0)^s) = ∑ i ∈ E, p i := by
  calc
    _ = ∑ i, if i ∈ E then p i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ E <;> simp [hi, Real.zero_rpow hs.ne', Real.one_rpow]
    _ = _ := Fintype.sum_ite_mem E p

lemma events (h : HC p q L s) (hs : 0 < s) (E : Finset α) (Z : Finset β) :
    (∑ i ∈ E, ∑ j ∈ Z, L i j) ≤
      (∑ i ∈ E, p i)^(1/s) * (∑ j ∈ Z, q j)^(1/s) := by
  classical
  have bound := h (fun i => if i ∈ E then 1 else 0) (fun j => if j ∈ Z then 1 else 0)
    (by intro i; split <;> norm_num) (by intro j; split <;> norm_num)
  have joint :
      (∑ i, ∑ j, L i j * (if i ∈ E then 1 else 0) * (if j ∈ Z then 1 else 0)) =
      ∑ i ∈ E, ∑ j ∈ Z, L i j := by
    calc
      _ = ∑ i, if i ∈ E then ∑ j ∈ Z, L i j else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ E
        · simp only [if_pos hi, mul_one, mul_ite, mul_zero]
          exact Fintype.sum_ite_mem Z (L i)
        simp [hi]
      _ = _ := Fintype.sum_ite_mem E (fun i => ∑ j ∈ Z, L i j)
  rw [joint, indicator_mass p E hs, indicator_mass q Z hs] at bound
  exact bound

lemma amplify (h : HC p q L s) (hs : 1 < s)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (rows : ∀ i, ∑ j, L i j = p i)
    (E : Finset α) (Z : Finset β) (imp : ∀ i ∈ E, ∀ j ∉ Z, L i j = 0) :
    (∑ i ∈ E, p i)^(s-1) ≤ ∑ j ∈ Z, q j := by
  have hE : 0 ≤ ∑ i ∈ E, p i := sum_nonneg fun i _ => hp i
  have hZ : 0 ≤ ∑ j ∈ Z, q j := sum_nonneg fun j _ => hq j
  have total : (∑ i ∈ E, ∑ j ∈ Z, L i j) = ∑ i ∈ E, p i := by
    refine sum_congr rfl fun i hi => ?_
    rw [← rows i]
    exact sum_subset (subset_univ Z) fun j _ hj => imp i hi j hj
  have pos : 0 < s := zero_lt_one.trans hs
  have bound := events h pos E Z
  rw [total, one_div, ← Real.mul_rpow hE hZ] at bound
  have raised := (Real.le_rpow_inv_iff_of_pos hE (mul_nonneg hE hZ) pos).mp bound
  rcases hE.eq_or_lt with zero | strict
  · rw [← zero, Real.zero_rpow (sub_pos.mpr hs).ne']
    exact hZ
  rw [Real.rpow_sub_one strict.ne', div_le_iff₀ strict, mul_comm _ (∑ i ∈ E, p i)]
  exact raised

end UHyper

end

section

namespace UHyper
open Finset

private lemma product_center {α : Type} [Fintype α]
    (p f : α → ℝ) (pt : ∑ i, p i = 1) :
    (∑ i, p i * (f i - (∑ k, p k * f k))) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, pt, one_mul, sub_self]

private lemma product_variance {α : Type} [Fintype α]
    (p f : α → ℝ) (pt : ∑ i, p i = 1) :
    (∑ i, p i * (f i - (∑ k, p k * f k))^2) =
      (∑ i, p i * (f i)^2) - (∑ i, p i * f i)^2 := by
  let a := ∑ k, p k * f k
  calc
    _ = ∑ i, (p i * (f i)^2 - p i * f i * (2*a) + p i * a^2) := by
      apply sum_congr rfl
      intro i _
      dsimp only [a]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, pt]
      dsimp only [a]
      ring

private lemma product_row {α β : Type} [Fintype α] [Fintype β]
    (L : α → β → ℝ) (p f : α → ℝ) (b : ℝ)
    (row : ∀ i, ∑ j, L i j = p i) :
    (∑ i, ∑ j, L i j * f i * b) = (∑ i, p i * f i) * b := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, ← sum_mul, row]

private lemma product_shift {α β : Type} [Fintype α] [Fintype β]
    (L : α → β → ℝ) (p f : α → ℝ) (q g : β → ℝ)
    (qt : ∑ j, q j = 1) (row : ∀ i, ∑ j, L i j = p i)
    (col : ∀ j, ∑ i, L i j = q j) :
    (∑ i, ∑ j, L i j * (f i - (∑ k, p k * f k)) * (g j - (∑ k, q k * g k))) =
      (∑ i, ∑ j, L i j * f i * g j) - (∑ i, p i * f i) * (∑ j, q j * g j) := by
  let a := ∑ k, p k * f k
  let b := ∑ k, q k * g k
  have hz : (∑ i, ∑ j, L i j * (g j - b) * a) = 0 := by
    rw [sum_comm]
    refine (product_row (fun j i => L i j) q (fun j => g j - b) a col).trans ?_
    dsimp only [b]
    rw [product_center q g qt, zero_mul]
  calc
    _ = ∑ i, ∑ j, (L i j * f i * g j - L i j * f i * b -
          L i j * (g j - b) * a) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp only [a, b]
      ring
    _ = _ := by
      simp only [sum_sub_distrib]
      rw [hz, sub_zero, product_row L p f b row]

private lemma product_scalar {a b x y z ρ u v : ℝ}
    (xn : 0 ≤ x) (yn : 0 ≤ y) (rn : 0 ≤ ρ) (un : 0 ≤ u) (vn : 0 ≤ v)
    (mix : (z - a*b)^2 ≤ ρ^2*x*y)
    (left : a^2 + ρ*x ≤ u^2) (right : b^2 + ρ*y ≤ v^2) :
    z ≤ u*v := by
  have cross : 2*a*b*(z - a*b) ≤ ρ*(a^2*y + b^2*x) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc
      _ = (4*a^2*b^2) * (z - a*b)^2 := by ring
      _ ≤ (4*a^2*b^2) * (ρ^2*x*y) := mul_le_mul_of_nonneg_left mix (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sq_nonneg ρ) (sq_nonneg (a^2*y - b^2*x))]
  refine le_of_sq_le_sq ?_ (mul_nonneg un vn)
  rw [mul_pow]
  calc
    _ ≤ (a^2 + ρ*x) * (b^2 + ρ*y) := by nlinarith only [cross, mix]
    _ ≤ _ := mul_le_mul left right (by positivity) (sq_nonneg u)

private lemma product_gain {α : Type} [Fintype α] {s H ρ : ℝ}
    (lo : 1 < s) (hi : s < 2) (hp : 1 ≤ H)
    (p : α → ℝ) (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (atom : ∀ i, 0 < p i → 1 ≤ p i * H^2)
    (f : α → ℝ) (fn : ∀ i, 0 ≤ f i)
    (bound : ρ ≤ (s-1)*H^(2*(s-2))) :
    (∑ i, p i * f i)^2 + ρ * (∑ i, p i * (f i - (∑ k, p k * f k))^2) ≤
      ((∑ i, p i * (f i)^s)^(1/s))^2 := by
  have pos : 0 ≤ ∑ i, p i * (f i - (∑ k, p k * f k))^2 :=
    sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _)
  refine (add_le_add (le_refl ((∑ i, p i * f i)^2))
    (mul_le_mul_of_nonneg_right bound pos)).trans ?_
  rw [product_variance p f pt]
  exact gain lo hi hp p pn pt atom f fn

lemma of_mixing {α β : Type} [Fintype α] [Fintype β] {s H ρ : ℝ}
    (lo : 1 < s) (hi : s < 2) (hp : 1 ≤ H)
    (p : α → ℝ) (q : β → ℝ) (L : α → β → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j) (_Ln : ∀ i j, 0 ≤ L i j)
    (pt : ∑ i, p i = 1) (qt : ∑ j, q j = 1)
    (row : ∀ i, ∑ j, L i j = p i) (col : ∀ j, ∑ i, L i j = q j)
    (pa : ∀ i, 0 < p i → 1 ≤ p i * H^2) (qa : ∀ j, 0 < q j → 1 ≤ q j * H^2)
    (rn : 0 ≤ ρ) (bound : ρ ≤ (s-1)*H^(2*(s-2)))
    (mix : ∀ (F : α → ℝ) (G : β → ℝ),
      (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, L i j * F i * G j)^2 ≤
        ρ^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2)) :
    HC p q L s := by
  intro f g fn gn
  have h := mix (fun i => f i - (∑ k, p k * f k))
    (fun j => g j - (∑ k, q k * g k)) (product_center p f pt) (product_center q g qt)
  rw [product_shift L p f q g qt row col] at h
  refine product_scalar ?_ ?_ rn ?_ ?_ h
    (product_gain lo hi hp p pn pt pa f fn bound)
    (product_gain lo hi hp q qn qt qa g gn bound)
  · exact sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _)
  · exact sum_nonneg fun j _ => mul_nonneg (qn j) (sq_nonneg _)
  · exact Real.rpow_nonneg
      (sum_nonneg fun i _ => mul_nonneg (pn i) (Real.rpow_nonneg (fn i) _)) _
  · exact Real.rpow_nonneg
      (sum_nonneg fun j _ => mul_nonneg (qn j) (Real.rpow_nonneg (gn j) _)) _

end UHyper

end

namespace UHyper
open Finset

lemma transport {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {p : α → ℝ} {q : β → ℝ} {L : α → β → ℝ} {s : ℝ}
    {a : γ → ℝ} {b : δ → ℝ} {K : γ → δ → ℝ}
    (h : HC p q L s) (e : α ≃ γ) (r : β ≃ δ)
    (pe : ∀ i, a (e i) = p i) (qe : ∀ j, b (r j) = q j)
    (le : ∀ i j, K (e i) (r j) = L i j) : HC a b K s := by
  intro f g hf hg
  have eq₁ : (∑ x, ∑ y, K x y * f x * g y) =
      ∑ i, ∑ j, L i j * f (e i) * g (r j) := by
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp r]
    simp only [le]
  have eq₂ : (∑ x, a x * f x ^ s) = ∑ i, p i * f (e i) ^ s := by
    rw [← Equiv.sum_comp e]; simp only [pe]
  have eq₃ : (∑ y, b y * g y ^ s) = ∑ j, q j * g (r j) ^ s := by
    rw [← Equiv.sum_comp r]; simp only [qe]
  rw [eq₁,eq₂,eq₃]
  exact h (fun i => f (e i)) (fun j => g (r j)) (fun i => hf _) (fun j => hg _)

lemma copies {α β : Type} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} {L : α → β → ℝ} {s : ℝ}
    (h : HC p q L s) (hs : 0 < s) (pn : ∀ i, 0 ≤ p i)
    (qn : ∀ j, 0 ≤ q j) (ln : ∀ i j, 0 ≤ L i j) (k : ℕ) :
    HC (fun x : Fin k → α => ∏ i, p (x i)) (fun y : Fin k → β => ∏ i, q (y i))
      (fun x y => ∏ i, L (x i) (y i)) s := by
  classical
  induction k with
  | zero =>
    intro f g fn gn
    simp only [Fintype.sum_unique,Fin.prod_univ_zero,one_mul,one_div]
    rw [Real.rpow_rpow_inv (fn _) hs.ne',Real.rpow_rpow_inv (gn _) hs.ne']
  | succ k ih =>
    have step := tensor (p' := fun _ (x : Fin k → α) => ∏ i, p (x i))
      (q' := fun _ (y : Fin k → β) => ∏ i, q (y i))
      (L' := fun _ _ (x : Fin k → α) (y : Fin k → β) => ∏ i, L (x i) (y i))
      hs ln (fun _ _ => prod_nonneg (fun _ _ => pn _))
      (fun _ _ => prod_nonneg (fun _ _ => qn _)) h (fun _ _ => ih)
    refine transport step (Fin.consEquiv (fun _ : Fin (k+1) => α))
      (Fin.consEquiv (fun _ : Fin (k+1) => β)) ?_ ?_ ?_
    · intro i
      rw [Fin.prod_univ_succ]; simp
    · intro j
      rw [Fin.prod_univ_succ]; simp
    · intro i j
      rw [Fin.prod_univ_succ]; simp

end UHyper

open Finset

theorem ulam_coupling_expansion {α β : Type} [Fintype α] [Fintype β] {s H ρ : ℝ}
    (lo : 1 < s) (hi : s < 2) (hp : 1 ≤ H)
    (p : α → ℝ) (q : β → ℝ) (L : α → β → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j) (ln : ∀ i j, 0 ≤ L i j)
    (pt : ∑ i, p i = 1) (qt : ∑ j, q j = 1)
    (row : ∀ i, ∑ j, L i j = p i) (col : ∀ j, ∑ i, L i j = q j)
    (pa : ∀ i, 0 < p i → 1 ≤ p i * H^2) (qa : ∀ j, 0 < q j → 1 ≤ q j * H^2)
    (rn : 0 ≤ ρ) (bound : ρ ≤ (s-1)*H^(2*(s-2)))
    (mix : ∀ (F : α → ℝ) (G : β → ℝ),
      (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, L i j * F i * G j)^2 ≤
        ρ^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2))
    (k : ℕ) (E : Finset (Fin k → α)) (Z : Finset (Fin k → β))
    (cover : ∀ x ∈ E, ∀ y ∉ Z, ∃ i, L (x i) (y i) = 0) :
    (∑ x ∈ E, ∏ i, p (x i))^(s-1) ≤ ∑ y ∈ Z, ∏ i, q (y i) := by
  have h := UHyper.of_mixing lo hi hp p q L pn qn ln pt qt row col pa qa rn bound mix
  have hk := UHyper.copies h (zero_lt_one.trans lo) pn qn ln k
  refine UHyper.amplify hk lo (fun x => prod_nonneg (fun _ _ => pn _))
    (fun y => prod_nonneg (fun _ _ => qn _)) ?_ E Z ?_
  · intro x
    rw [← Fintype.prod_sum (fun (i : Fin k) (j : β) => L (x i) j)]
    simp only [row]
  intro x xe y yz
  obtain ⟨i,hi⟩ := cover x xe y yz
  exact prod_eq_zero (mem_univ i) hi
