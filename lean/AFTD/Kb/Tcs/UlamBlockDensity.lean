import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ulam_block_density

Topic: combinatorics   Node: b0e8a196e1e5

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

Partition the slots of a permutation into five blocks of sizes at least 2bn. Use the four edges 01, 12, 23 and 24. In a nonempty family A, suppose every occupied fiber obtained by fixing the occupants outside the two blocks of an edge contains at least a γ fraction of all permutations of those remaining slots. Then A has density at least δ>0 depending only on b and γ.
-/

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {n : ℕ}
def part (c : Fin n → Fin 5) (u : Fin 5) (R : Pool n) := R.filter (fun i => c i = u)
def lft : Fin 4 → Fin 5 := ![0,1,2,2]
def rgt : Fin 4 → Fin 5 := ![1,2,3,4]
def edge (c : Fin n → Fin 5) (e : Fin 4) (R : Pool n) :=
  R.filter (fun i => c i = lft e ∨ c i = rgt e)
def cost (R : Pool n) (p : Fin n → ℝ) :=
  ∑ i ∈ R, p i * Real.log ((R.card:ℝ) * p i / ∑ a ∈ R, p a)
def frac (c : Fin n → Fin 5) (u : Fin 5) (R : Pool n) : ℝ :=
  ((part c u R).card:ℝ)/R.card
def drift (c : Fin n → Fin 5) (R : Pool n) : ℝ :=
  ((R.card:ℝ)-1) * ∑ u, (frac c u R - frac c u univ)^6

def child (A : Fam n) (j i : Fin n) := A.filter fun w => w j = i
def count (A : Fam n) (j i : Fin n) : ℝ := (child A j i).card
-- Words map label j to slot w j. Use outside U only, with fixed U throughout. R ⊆ univ are remaining slots.
def slab (A : Fam n) (U : Pool n) (w : Word n) := A.filter fun v => ∀ i ∉ U, w.symm i = v.symm i
def info (A : Fam n) (U R : Pool n) : ℝ :=
  ∑ w ∈ A, Real.log (((R ∩ U).card.factorial:ℝ)/(slab A U w).card)

end
end UFourGaps

open Finset UBound
open scoped Classical

namespace UFourGaps
noncomputable section
variable {n : ℕ}

-- The three squares bound the terms of degrees two through six in the increment.
private lemma pay_expand (a x : ℝ) (lo : -1 ≤ x) (hi : x ≤ 1) :
    (a+x)^6 ≤ a^6 + 6*a^5*x + 39*a^4 + 18 := by
  have x2 : x^2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have x6 : x^6 ≤ 1 := by
    rw [show (6 : ℕ) = 2*3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg x) x2 3).trans_eq (one_pow _)
  have quad : a^4 * x^2 ≤ a^4 * 1 :=
    mul_le_mul_of_nonneg_left x2 (by positivity)
  linarith only [quad, x6, sq_nonneg (a*x*(a-x)), sq_nonneg (x^2*(a-x)),
    sq_nonneg (x*(a^2-x^2))]

-- The maximum of 39*y^2-y^3 on y ≥ 0 is attained at y = 26.
private lemma pay_fourth (t z : ℝ) (tp : 0 < t) :
    39*z^4 ≤ t*z^6 + 8788/t^2 := by
  calc
    _ ≤ (t^3*z^6 + 8788)/t^2 := by
      rw [le_div_iff₀ (by positivity : 0 < t^2)]
      have h := mul_nonneg (sq_nonneg (t*z^2-26)) (show 0 ≤ t*z^2+13 by positivity)
      linarith only [h]
    _ = _ := by field_simp <;> ring

-- Use r/(r+1) for the bounded part of the potential so its value at zero is zero.
private def payPot (r z : ℝ) : ℝ := r^2*z^6 + 52836*r/(r+1)

private lemma pay_loss (t : ℝ) (ht : 1 ≤ t) :
    8788/t^2 + 18/t^4 + 52836*t/(t+1) ≤ 52836*(t+1)/(t+1+1) := by
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have low : 18/t^4 ≤ 18/t^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ ht (by decide))
  have step : 8806/t^2 ≤ 52836/((t+1)*(t+1+1)) := by
    rw [div_le_div_iff₀ (by positivity : 0 < t^2) (by positivity : 0 < (t+1)*(t+1+1))]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 5*t+2 by positivity)]
  calc
    _ ≤ 8788/t^2 + 18/t^2 + 52836*t/(t+1) :=
      add_le_add (add_le_add le_rfl low) le_rfl
    _ = 8806/t^2 + 52836*t/(t+1) := by ring
    _ ≤ 52836/((t+1)*(t+1+1)) + 52836*t/(t+1) := add_le_add step le_rfl
    _ = _ := by field_simp <;> ring

private lemma pay_step (t z x : ℝ) (ht : 1 ≤ t) (lo : -1 ≤ x) (hi : x ≤ 1) :
    t*z^6 + payPot t (z+x/t) ≤ payPot (t+1) z + 6*t*z^5*x := by
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have expand : t^2*(z+x/t)^6 ≤ t^2*z^6 + 6*t*z^5*x + 39*z^4 + 18/t^4 := by
    calc
      _ = (t*z+x)^6 / t^4 := by field_simp <;> ring
      _ ≤ ((t*z)^6 + 6*(t*z)^5*x + 39*(t*z)^4 + 18) / t^4 :=
        div_le_div_of_nonneg_right (pay_expand (t*z) x lo hi) (by positivity)
      _ = _ := by field_simp <;> ring
  unfold payPot
  linarith only [expand, pay_fourth t z tp, pay_loss t ht, show 0 ≤ z^6 by positivity]

private lemma pay_remove (c : Fin n → Fin 5) (u : Fin 5) (R : Pool n)
    (hr : 2 ≤ R.card) (i : Fin n) (hi : i ∈ R) :
    frac c u (R.erase i) =
      frac c u R + (frac c u R - (if c i = u then 1 else 0))/((R.card : ℝ)-1) := by
  have num : ((part c u (R.erase i)).card : ℝ) =
      ((part c u R).card : ℝ) - (if c i = u then 1 else 0) := by
    have eq : part c u (R.erase i) = (part c u R).erase i := by
      unfold part
      rw [filter_erase]
    rw [eq]
    by_cases h : c i = u
    · have mi : i ∈ part c u R := mem_filter.mpr ⟨hi,h⟩
      rw [if_pos h, cast_card_erase_of_mem mi]
    · have mi : i ∉ part c u R := fun h' => h (mem_filter.mp h').2
      rw [if_neg h, erase_eq_of_notMem mi, sub_zero]
  have den : ((R.erase i).card : ℝ) = (R.card : ℝ)-1 := cast_card_erase_of_mem hi
  have h2 : 2 ≤ (R.card : ℝ) := by exact_mod_cast hr
  have rp : 0 < (R.card : ℝ) := by linarith only [h2]
  have tp : 0 < (R.card : ℝ)-1 := by linarith only [h2]
  unfold frac
  rw [num, den]
  field_simp <;> ring

private lemma pay_piece (c : Fin n → Fin 5) (u : Fin 5) (R : Pool n) (hR : R.Nonempty) :
    (R.card : ℝ) * (((R.card : ℝ)-1) * (frac c u R - frac c u univ)^6) +
      (∑ i ∈ R, payPot (R.erase i).card (frac c u (R.erase i) - frac c u univ)) ≤
    (R.card : ℝ) * payPot R.card (frac c u R - frac c u univ) := by
  by_cases hr : 2 ≤ R.card
  · let r : ℝ := R.card
    let z := frac c u R - frac c u univ
    let x (i : Fin n) := frac c u R - (if c i = u then 1 else 0)
    have h2 : 2 ≤ r := by unfold r; exact_mod_cast hr
    have rp : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
    have q0 : 0 ≤ frac c u R := div_nonneg (Nat.cast_nonneg _) rp.le
    have q1 : frac c u R ≤ 1 := by
      unfold frac
      apply (div_le_one rp).mpr
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have zero : (∑ i ∈ R, x i) = 0 := by
      unfold x
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      change (R.card : ℝ) * (((part c u R).card : ℝ) / R.card) - (part c u R).card = 0
      rw [mul_div_cancel₀ _ rp.ne', sub_self]
    have each (i : Fin n) (hi : i ∈ R) :
        (r-1)*z^6 + payPot (R.erase i).card (frac c u (R.erase i) - frac c u univ) ≤
          payPot r z + 6*(r-1)*z^5*x i := by
      have bounds : -1 ≤ x i ∧ x i ≤ 1 := by
        unfold x
        split <;> constructor <;> linarith only [q0, q1]
      have st := pay_step (r-1) z (x i) (by linarith only [h2]) bounds.1 bounds.2
      rw [sub_add_cancel] at st
      have er : ((R.erase i).card : ℝ) = r-1 := cast_card_erase_of_mem hi
      have next : frac c u (R.erase i) - frac c u univ = z + x i/(r-1) := by
        rw [pay_remove c u R hr i hi]
        unfold z x r
        ring
      rw [er, next]
      exact st
    have total := sum_le_sum (s := R) each
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, zero, mul_zero, add_zero] at total
    exact total
  · have one : R.card = 1 := by have := card_pos.mpr hR; omega
    have empty : (∑ i ∈ R, payPot (R.erase i).card
        (frac c u (R.erase i) - frac c u univ)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp [payPot, card_erase_of_mem hi, one]
    rw [empty, one, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero, one_mul]
    unfold payPot
    positivity

lemma pay : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n : ℕ} (c : Fin n → Fin 5), ∃ V : Pool n → ℝ,
    V univ ≤ C ∧ 0 ≤ V ∅ ∧
    ∀ R : Pool n, R.Nonempty →
      R.card * drift c R + (∑ i ∈ R, V (R.erase i)) ≤ (R.card:ℝ) * V R := by
  refine ⟨5*52836, by positivity, ?_⟩
  intro n c
  let V (R : Pool n) := ∑ u, payPot R.card (frac c u R - frac c u univ)
  refine ⟨V, ?_, ?_, ?_⟩
  · unfold V
    calc
      _ ≤ ∑ _u : Fin 5, (52836 : ℝ) := by
        refine sum_le_sum fun u _ => ?_
        unfold payPot
        rw [sub_self, zero_pow (by decide : (6 : ℕ) ≠ 0), mul_zero, zero_add]
        rw [div_le_iff₀ (by positivity)]
        linarith
      _ = _ := by simp [nsmul_eq_mul]
  · simp [V, payPot]
  · intro R hR
    have h := sum_le_sum (s := univ) fun u _ => pay_piece c u R hR
    simp only [sum_add_distrib, ← mul_sum] at h
    rw [sum_comm] at h
    exact h

end
end UFourGaps

open Finset UBound
open scoped Classical BigOperators
namespace UFourGaps
noncomputable section
variable {n : ℕ}

-- Compare costs at different reference means. For a subset of slots this
-- permits a separate charge for its own cost and for the change of mean.
private def entGap (x y : ℝ) : ℝ := x * (Real.log x - Real.log y) - x + y

private lemma ent_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ entGap x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [Real.sqrt_zero, entGap]
    linarith only [Real.sq_sqrt hy]
  have sx := Real.sqrt_pos_of_pos h
  have sy := Real.sqrt_pos_of_pos (hz h)
  have logle := Real.log_le_sub_one_of_pos (div_pos sy sx)
  rw [Real.log_div sy.ne' sx.ne', Real.log_sqrt hy, Real.log_sqrt hx] at logle
  have aux : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff sx.ne']
    calc
      _ = (√x)^2 * √y := by rw [Real.sq_sqrt hx]
      _ = _ := by ring
  have t := mul_le_mul_of_nonneg_left logle hx
  rw [mul_sub x (√y / √x) 1, aux, mul_one] at t
  unfold entGap
  linarith only [t, Real.sq_sqrt hx, Real.sq_sqrt hy]

-- For the upper estimate we will use the largest of the five block means.
private lemma ent_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    entGap x y ≤ 4 * (√x - √y)^2 := by
  have hy := hx.trans hxy
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [entGap, Real.sqrt_zero]
    linarith only [Real.sq_sqrt hy, hy]
  have hp := h.trans_le hxy
  have hl := Real.log_le_sub_one_of_pos (div_pos h hp)
  rw [Real.log_div h.ne' hp.ne'] at hl
  have hsum : (√x + √y)^2 ≤ 4 * y := by
    linarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x - √y), hxy]
  calc
    _ ≤ x * (x/y - 1) - x + y := by
      unfold entGap
      exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left hl hx) le_rfl) le_rfl
    _ = (x-y)^2 / y := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ hp]
      calc
        _ = (√x + √y)^2 * (√x - √y)^2 := by
          rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
        _ ≤ (4*y) * (√x - √y)^2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
        _ = _ := by ring

private def entMean (S : Pool n) (p : Fin n → ℝ) : ℝ := 𝔼 i ∈ S, p i

private lemma ent_mean_nonneg (S : Pool n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ entMean S p := expect_nonneg (s := S) (f := p) fun i _ => hp i

private lemma ent_mean_pos {S : Pool n} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {i : Fin n} (hi : i ∈ S) (pi : 0 < p i) :
    0 < entMean S p := expect_pos' (s := S) (f := p) (fun j _ => hp j) ⟨i, hi, pi⟩

private lemma ent_mean_sum (S : Pool n) (p : Fin n → ℝ) :
    (S.card:ℝ) * entMean S p = ∑ i ∈ S, p i := card_mul_expect S p

private lemma ent_sum (S : Pool n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (y : ℝ) :
    (∑ i ∈ S, entGap (p i) y) = cost S p + (S.card:ℝ) * entGap (entMean S p) y := by
  have point (i : Fin n) (hi : i ∈ S) :
      entGap (p i) y =
        p i * Real.log ((S.card:ℝ) * p i / ∑ j ∈ S, p j) +
        (p i * (Real.log (entMean S p) - Real.log y) - p i + y) := by
    rcases (hp i).eq_or_lt with h | h
    · simp [entGap, ← h]
    have hs : 0 < (S.card:ℝ) := by
      exact_mod_cast (card_pos.mpr (show S.Nonempty from ⟨i, hi⟩))
    rw [← ent_mean_sum S p, mul_div_mul_left _ _ hs.ne',
      Real.log_div h.ne' (ent_mean_pos hp hi h).ne']
    unfold entGap
    ring
  calc
    _ = ∑ i ∈ S, (p i * Real.log ((S.card:ℝ) * p i / ∑ j ∈ S, p j) +
        (p i * (Real.log (entMean S p) - Real.log y) - p i + y)) := sum_congr rfl point
    _ = _ := by
      rw [sum_add_distrib]
      change cost S p + _ = cost S p + _
      refine congrArg (fun z => cost S p + z) ?_
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
        ← ent_mean_sum S p]
      unfold entGap
      ring

private lemma ent_at_mean (S : Pool n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ S, entGap (p i) (entMean S p)) = cost S p := by
  rw [ent_sum S hp]
  simp [entGap]

private lemma ent_term {S : Pool n} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {i : Fin n} (hi : i ∈ S) : 0 ≤ entGap (p i) (entMean S p) :=
  (sq_nonneg _).trans (ent_lower (hp i) (ent_mean_nonneg S hp) (ent_mean_pos hp hi))

private lemma ent_nonneg (S : Pool n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ cost S p := by
  rw [← ent_at_mean S hp]
  exact sum_nonneg fun _ hi => ent_term hp hi

private lemma ent_reference (S : Pool n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {y : ℝ} (hy : 0 ≤ y) (hy' : ∀ i ∈ S, 0 < p i → 0 < y) :
    cost S p + (S.card:ℝ) * (√(entMean S p) - √y)^2 ≤ ∑ i ∈ S, entGap (p i) y := by
  have hz : 0 < entMean S p → 0 < y := by
    intro h
    by_contra bad
    have z : entMean S p = 0 := expect_eq_zero (s := S) (f := p) fun i hi =>
      le_antisymm (le_of_not_gt fun pi => bad (hy' i hi pi)) (hp i)
    exact h.ne' z
  rw [ent_sum S hp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (ent_lower (ent_mean_nonneg S hp) hy hz) (Nat.cast_nonneg _))

private lemma ent_subset {S R : Pool n} (sub : S ⊆ R) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    cost S p + (S.card:ℝ) * (√(entMean S p) - √(entMean R p))^2 ≤ cost R p := by
  calc
    _ ≤ ∑ i ∈ S, entGap (p i) (entMean R p) :=
      ent_reference S hp (ent_mean_nonneg R hp) fun _ hi => ent_mean_pos hp (sub hi)
    _ ≤ ∑ i ∈ R, entGap (p i) (entMean R p) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ hi _ => ent_term hp hi
    _ = _ := ent_at_mean R hp

-- Pass from an edge mean to its endpoints, then from the central vertex 2
-- to all five vertices. All distances use square roots of the means.
private lemma ent_triangle {a E x y z : ℝ} (ha : 0 ≤ a)
    (hx : a*(x-z)^2 ≤ E) (hy : a*(y-z)^2 ≤ E) : a*(x-y)^2 ≤ 4*E := by
  linarith only [hx, hy, mul_nonneg ha (sq_nonneg (x+y-2*z))]

private lemma ent_tree {a E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E) (g : Fin 5 → ℝ)
    (he : ∀ e, a * (g (lft e) - g (rgt e))^2 ≤ 4*E) (u v : Fin 5) :
    a * (g u - g v)^2 ≤ 64*E := by
  have h01 : a * (g 0 - g 1)^2 ≤ 4*E := he 0
  have h12 : a * (g 1 - g 2)^2 ≤ 4*E := he 1
  have h23 : a * (g 2 - g 3)^2 ≤ 4*E := he 2
  have h24 : a * (g 2 - g 4)^2 ≤ 4*E := he 3
  have near (j : Fin 5) : a * (g j - g 2)^2 ≤ 16*E := by
    fin_cases j
    · change a * (g 0 - g 2)^2 ≤ 16*E
      have h21 : a * (g 2 - g 1)^2 ≤ 4*E := by rw [sub_sq_comm]; exact h12
      linarith only [ent_triangle ha h01 h21]
    · change a * (g 1 - g 2)^2 ≤ 16*E
      linarith only [h12, hE]
    · change a * (g 2 - g 2)^2 ≤ 16*E
      rw [sub_self]
      linarith only [hE]
    · change a * (g 3 - g 2)^2 ≤ 16*E
      rw [sub_sq_comm]
      linarith only [h23, hE]
    · change a * (g 4 - g 2)^2 ≤ 16*E
      rw [sub_sq_comm]
      linarith only [h24, hE]
  linarith only [ent_triangle ha (near u) (near v)]

private lemma ent_incident (u : Fin 5) : ∃ e : Fin 4, u = lft e ∨ u = rgt e := by
  fin_cases u
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨1, Or.inr rfl⟩
  · exact ⟨2, Or.inr rfl⟩
  · exact ⟨3, Or.inr rfl⟩

private lemma ent_edges {b E : ℝ} (hb : 0 < b) (hE : 0 ≤ E)
    (c : Fin n → Fin 5) (R : Pool n) (hr : 0 < (R.card:ℝ))
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hf : ∀ u, b ≤ frac c u R)
    (cap : ∀ e, cost (edge c e R) p ≤ E) :
    (∀ u, cost (part c u R) p ≤ E) ∧
    ∀ u v, (b*R.card) * (√(entMean (part c u R) p) - √(entMean (part c v R) p))^2 ≤
      64*E := by
  have one (e : Fin 4) (u : Fin 5) (hu : u = lft e ∨ u = rgt e) :
      cost (part c u R) p ≤ E ∧
      (b*R.card) * (√(entMean (part c u R) p) - √(entMean (edge c e R) p))^2 ≤ E := by
    have sub : part c u R ⊆ edge c e R := by
      intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem, hu.elim (fun h => Or.inl (eq.trans h))
        (fun h => Or.inr (eq.trans h))⟩
    have h := (ent_subset sub hp).trans (cap e)
    have size : b * (R.card:ℝ) ≤ ((part c u R).card:ℝ) :=
      (le_div_iff₀ hr).mp (hf u)
    constructor
    · refine le_trans ?_ h
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · refine le_trans ?_ h
      exact (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans
        (le_add_of_nonneg_left (ent_nonneg (part c u R) hp))
  constructor
  · intro u
    obtain ⟨e, hu⟩ := ent_incident u
    exact (one e u hu).1
  · refine ent_tree (mul_pos hb hr).le hE (fun u => √(entMean (part c u R) p)) ?_
    intro e
    exact ent_triangle (mul_pos hb hr).le (one e _ (Or.inl rfl)).2 (one e _ (Or.inr rfl)).2

private lemma ent_block {b E y : ℝ} (hb : 0 < b) {S R : Pool n} (sub : S ⊆ R)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hy : entMean S p ≤ y)
    (hc : cost S p ≤ E)
    (spread : (b*R.card) * (√(entMean S p) - √y)^2 ≤ 64*E) :
    (∑ i ∈ S, entGap (p i) y) ≤ (1 + 256/b)*E := by
  have sz : (S.card:ℝ) ≤ (R.card:ℝ) := by exact_mod_cast card_le_card sub
  have scale : (R.card:ℝ) * (4 * (√(entMean S p) - √y)^2) ≤ (256/b)*E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith only [spread]
  rw [ent_sum S hp, add_mul, one_mul]
  refine add_le_add hc ?_
  calc
    _ ≤ (S.card:ℝ) * (4 * (√(entMean S p) - √y)^2) :=
      mul_le_mul_of_nonneg_left (ent_upper (ent_mean_nonneg S hp) hy) (Nat.cast_nonneg _)
    _ ≤ (R.card:ℝ) * (4 * (√(entMean S p) - √y)^2) :=
      mul_le_mul_of_nonneg_right sz (by positivity)
    _ ≤ _ := scale

/-- Compare the cost of all slots to the four edge costs when every block
has relative size at least b. No normalization of the weights is required. -/
lemma balanced {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (c : Fin n → Fin 5) (R : Pool n) (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i) → (∀ u, b ≤ frac c u R) →
      cost R p ≤ K * ∑ e, cost (edge c e R) p := by
  refine ⟨5 * (1 + 256/b), by positivity, ?_⟩
  intro n c R p hp hf
  have hr : 0 < (R.card:ℝ) := by
    by_contra! bad
    have z := le_antisymm bad (Nat.cast_nonneg R.card)
    have h := hf 0
    rw [frac, z, div_zero] at h
    exact hb.not_ge h
  let E := ∑ e, cost (edge c e R) p
  have hE : 0 ≤ E := sum_nonneg fun _ _ => ent_nonneg _ hp
  have cap (e : Fin 4) : cost (edge c e R) p ≤ E :=
    single_le_sum (f := fun j => cost (edge c j R) p)
      (fun _ _ => ent_nonneg _ hp) (mem_univ e)
  obtain ⟨block, spread⟩ := ent_edges hb hE c R hr hp hf cap
  obtain ⟨v, _, mx⟩ := exists_max_image univ (fun u => entMean (part c u R) p) univ_nonempty
  let y := entMean (part c v R) p
  have top (u : Fin 5) : entMean (part c u R) p ≤ y := mx u (mem_univ u)
  have good (i : Fin n) (hi : i ∈ R) (pi : 0 < p i) : 0 < y := by
    have mem : i ∈ part c (c i) R := mem_filter.mpr ⟨hi, rfl⟩
    exact (ent_mean_pos hp mem pi).trans_le (top (c i))
  change cost R p ≤ 5 * (1 + 256/b) * E
  calc
    _ ≤ ∑ i ∈ R, entGap (p i) y := by
      refine le_trans ?_ (ent_reference R hp (ent_mean_nonneg (part c v R) hp) good)
      exact le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _))
    _ = ∑ u, ∑ i ∈ part c u R, entGap (p i) y :=
      (sum_fiberwise R c (fun i => entGap (p i) y)).symm
    _ ≤ ∑ _u : Fin 5, (1 + 256/b)*E := by
      refine sum_le_sum fun u _ => ?_
      have sub : part c u R ⊆ R := filter_subset _ _
      exact ent_block hb sub hp (top u) (block u) (spread u v)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num <;> ring

end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {n : ℕ}

-- Exchange two rows with the same occupants outside U.
private lemma info_exchange (B C : Fam n) (U : Pool n) (g : Word n → Word n → ℝ) :
    (∑ w ∈ C, ∑ v ∈ slab B U w, g w v) =
      ∑ v ∈ B, ∑ w ∈ slab C U v, g w v := by
  unfold slab
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have e : (∀ i ∉ U, w.symm i = v.symm i) ↔ (∀ i ∉ U, v.symm i = w.symm i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  exact if_congr e rfl rfl

private lemma info_same {C : Fam n} {U : Pool n} {v w : Word n}
    (hw : w ∈ slab C U v) : slab C U w = slab C U v := by
  have e : ∀ i ∉ U, v.symm i = w.symm i := (mem_filter.mp hw).2
  ext u
  simp only [slab, mem_filter]
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨hu, fun i hi => (e i hi).trans (h i hi)⟩
  rintro ⟨hu, h⟩
  exact ⟨hu, fun i hi => (e i hi).symm.trans (h i hi)⟩

-- Each row of B contributes one unit if its outside assignment occurs
-- in C. It contributes zero otherwise.
private lemma info_ratio (B C : Fam n) (U : Pool n) :
    (∑ w ∈ C, ((slab B U w).card : ℝ) / (slab C U w).card) ≤ (B.card : ℝ) := by
  calc
    _ = ∑ w ∈ C, ∑ _v ∈ slab B U w, ((slab C U w).card : ℝ)⁻¹ := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = ∑ v ∈ B, ∑ w ∈ slab C U v, ((slab C U w).card : ℝ)⁻¹ :=
      info_exchange B C U (fun w _ => ((slab C U w).card : ℝ)⁻¹)
    _ ≤ ∑ _v ∈ B, (1 : ℝ) := by
      refine sum_le_sum fun v _ => ?_
      calc
        _ = ∑ _w ∈ slab C U v, ((slab C U v).card : ℝ)⁻¹ :=
          sum_congr rfl fun w hw => by rw [info_same hw]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          by_cases h : ((slab C U v).card : ℝ) = 0
          · simp [h]
          rw [mul_inv_cancel₀ h]
    _ = _ := by simp

private lemma info_log_step {q b c t a d : ℝ}
    (hq : 0 < q) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) (ha : 0 < a) (hd : 0 < d) :
    Real.log (q*c/t) + Real.log (b/d) ≤
      Real.log (q*b/a) + (c/t * (a/d) - 1) := by
  have e : q*c/t * (b/d) = q*b/a * (c/t * (a/d)) := by field_simp <;> ring
  rw [← Real.log_mul (show q*c/t ≠ 0 by positivity) (show b/d ≠ 0 by positivity), e,
    Real.log_mul (show q*b/a ≠ 0 by positivity) (show c/t * (a/d) ≠ 0 by positivity)]
  exact add_le_add le_rfl (Real.log_le_sub_one_of_pos (by positivity))

private lemma info_slab_pos {B : Fam n} (U : Pool n) {w : Word n} (hw : w ∈ B) :
    0 < ((slab B U w).card : ℝ) := by
  have ne : (slab B U w).Nonempty := ⟨w, mem_filter.mpr ⟨hw, fun _ _ => rfl⟩⟩
  exact_mod_cast card_pos.mpr ne

-- C is one child. B contains all rows choosing a slot of the edge.
private lemma info_piece (B C : Fam n) (U : Pool n) (sub : C ⊆ B) {q b : ℝ}
    (hq : 0 < q) (hb : 0 < b) :
    (C.card : ℝ) * Real.log (q*C.card/B.card) +
        (∑ w ∈ C, Real.log (b/(slab C U w).card)) ≤
      ∑ w ∈ C, Real.log (q*b/(slab B U w).card) := by
  by_cases ne : C.Nonempty
  · have hc : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr ne
    have ht : 0 < (B.card : ℝ) := by exact_mod_cast (card_pos.mpr ne).trans_le (card_le_card sub)
    let s := (C.card : ℝ) / B.card
    let v (w : Word n) := ((slab B U w).card : ℝ) / (slab C U w).card
    have rem : (∑ w ∈ C, (s * v w - 1)) ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      refine sub_nonpos.mpr ?_
      calc
        _ ≤ s * B.card := mul_le_mul_of_nonneg_left (info_ratio B C U) (div_pos hc ht).le
        _ = _ := div_mul_cancel₀ _ ht.ne'
    calc
      _ = ∑ w ∈ C, (Real.log (q*C.card/B.card) + Real.log (b/(slab C U w).card)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ C, (Real.log (q*b/(slab B U w).card) + (s * v w - 1)) :=
        sum_le_sum fun w hw => info_log_step hq hb hc ht
          (info_slab_pos U (sub hw)) (info_slab_pos U hw)
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_of_nonpos_right rem
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp

private lemma info_counts (A : Fam n) (I : Pool n) (j : Fin n) :
    (∑ i ∈ I, count A j i) = ((A.filter fun w => w j ∈ I).card : ℝ) := by
  simpa only [count, child, sum_const, nsmul_eq_mul, mul_one] using
    sum_fiberwise_eq_sum_filter A I (fun w : Word n => w j) (fun _ => (1 : ℝ))

private lemma info_fixed {U : Pool n} {i j : Fin n} {w v : Word n}
    (e : ∀ k ∉ U, w.symm k = v.symm k) (hi : i ∉ U) (wi : w j = i) : v j = i := by
  have h : v.symm i = j := (e i hi).symm.trans (by rw [← wi]; simp)
  simpa using (congrArg v h).symm

-- When the slot lies outside U, both the slab and the number of remaining
-- slots inside U are unchanged.
private lemma info_out (A : Fam n) (U R : Pool n) (j i : Fin n) (hi : i ∉ U) :
    info (child A j i) U (R.erase i) =
      ∑ w ∈ child A j i, Real.log (((R ∩ U).card.factorial : ℝ) / (slab A U w).card) := by
  have er : R.erase i ∩ U = R ∩ U := by
    ext k
    by_cases h : k = i
    · subst k
      simp [hi]
    simp [h]
  unfold info
  rw [er]
  refine sum_congr rfl fun w hw => ?_
  have wi : w j = i := (mem_filter.mp hw).2
  have eq : slab (child A j i) U w = slab A U w := by
    ext v
    simp only [slab, child, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, info_fixed h.2 hi wi⟩, h.2⟩⟩
  rw [eq]

private lemma info_fact (U R : Pool n) (i : Fin n) (hi : i ∈ R ∩ U) :
    ((R ∩ U).card.factorial : ℝ) =
      ((R ∩ U).card : ℝ) * ((R.erase i ∩ U).card.factorial : ℝ) := by
  have er : R.erase i ∩ U = (R ∩ U).erase i := by
    ext k
    simp only [mem_inter, mem_erase]
    tauto
  rw [er]
  have h : (R ∩ U).card.factorial = (R ∩ U).card * ((R ∩ U).erase i).card.factorial := by
    rw [← card_erase_add_one hi, Nat.factorial_succ]
  exact_mod_cast h

private lemma info_in (A : Fam n) (U R : Pool n) (j i : Fin n)
    (ok : ∀ w ∈ A, w j ∈ R) (hi : i ∈ R ∩ U) :
    count A j i * Real.log (((R ∩ U).card : ℝ) * count A j i /
      ∑ a ∈ R ∩ U, count A j a) + info (child A j i) U (R.erase i) ≤
      ∑ w ∈ child A j i, Real.log (((R ∩ U).card.factorial : ℝ) / (slab A U w).card) := by
  let B := A.filter fun v => v j ∈ R ∩ U
  have sub : child A j i ⊆ B := by
    intro w hw
    obtain ⟨ha, wi⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ha, by rw [wi]; exact hi⟩
  have eq (w : Word n) (hw : w ∈ child A j i) : slab B U w = slab A U w := by
    have wu : w j ∈ U := (mem_inter.mp (mem_filter.mp (sub hw)).2).2
    ext v
    simp only [slab, B, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    rintro ⟨hv, e⟩
    have vu : v j ∈ U := by
      by_contra no
      have same : w j = v j := info_fixed (w := v) (v := w) (j := j)
        (fun k hk => (e k hk).symm) no rfl
      exact no (same ▸ wu)
    exact ⟨⟨hv, mem_inter.mpr ⟨ok v hv, vu⟩⟩, e⟩
  have hq : 0 < ((R ∩ U).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (R ∩ U).Nonempty from ⟨i, hi⟩)
  have hb : 0 < ((R.erase i ∩ U).card.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (R.erase i ∩ U).card
  rw [info_counts]
  refine (info_piece B (child A j i) U sub hq hb).trans_eq ?_
  refine sum_congr rfl fun w hw => ?_
  rw [eq w hw, info_fact U R i hi]

lemma info_bound (A : Fam n) (U R : Pool n) (j : Fin n) (ok : ∀ w ∈ A, w j ∈ R) :
    cost (R ∩ U) (count A j) + (∑ i ∈ R, info (child A j i) U (R.erase i)) ≤ info A U R := by
  let charge (i : Fin n) := count A j i * Real.log (((R ∩ U).card : ℝ) * count A j i /
    ∑ a ∈ R ∩ U, count A j a)
  let parent (w : Word n) := Real.log (((R ∩ U).card.factorial : ℝ) / (slab A U w).card)
  have expand : cost (R ∩ U) (count A j) = ∑ i ∈ R, if i ∈ U then charge i else 0 := by
    have e : R.filter (fun i => i ∈ U) = R ∩ U := by ext i; simp
    rw [← sum_filter, e] <;> rfl
  have step (i : Fin n) (hi : i ∈ R) :
      (if i ∈ U then charge i else 0) + info (child A j i) U (R.erase i) ≤
        ∑ w ∈ child A j i, parent w := by
    by_cases hu : i ∈ U
    · rw [if_pos hu]
      exact info_in A U R j i ok (mem_inter.mpr ⟨hi, hu⟩)
    rw [if_neg hu, zero_add]
    exact (info_out A U R j i hu).le
  rw [expand, ← sum_add_distrib]
  exact (sum_le_sum step).trans_eq (sum_fiberwise_of_maps_to (g := fun w : Word n => w j) ok parent)

end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {n : ℕ}

def fullInfo (A : Fam n) (R : Pool n) : ℝ :=
  (A.card:ℝ) * Real.log ((R.card.factorial:ℝ)/A.card)

lemma count_sum (A : Fam n) (R : Pool n) (j : Fin n) (ok : ∀ w ∈ A, w j ∈ R) :
    ∑ i ∈ R, count A j i = (A.card:ℝ) := by
  simpa only [child,count,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to (g := fun w : Word n => w j) ok (fun _ => (1:ℝ))

lemma split_full (A : Fam n) (R : Pool n) (j : Fin n) (ok : ∀ w ∈ A, w j ∈ R) :
    fullInfo A R = cost R (count A j) + ∑ i ∈ R, fullInfo (child A j i) (R.erase i) := by
  unfold cost
  rw [count_sum A R j ok, ← sum_add_distrib]
  let L := Real.log ((R.card.factorial:ℝ)/A.card)
  change (A.card:ℝ)*L = _
  calc
    _ = ∑ i ∈ R, count A j i * L := by rw [← sum_mul, count_sum A R j ok]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have fact : (R.card.factorial:ℝ) = R.card * ((R.erase i).card.factorial:ℝ) := by
        exact_mod_cast (show R.card.factorial = R.card * (R.erase i).card.factorial by
          have h := Nat.factorial_succ (R.erase i).card
          rwa [card_erase_add_one hi] at h)
      have rp := card_pos.mpr (show R.Nonempty from ⟨i,hi⟩)
      have fp := Nat.factorial_pos (R.erase i).card
      unfold fullInfo L count
      by_cases em : (child A j i).card = 0
      · simp [em]
      have cp := Nat.pos_of_ne_zero em
      have ap := cp.trans_le (show (child A j i).card ≤ A.card from card_filter_le _ _)
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),fact]
      congr 2
      field_simp

lemma cost_floor (S : Pool n) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) : 0 ≤ cost S p := by
  let t := ∑ i ∈ S, p i
  have nt : 0 ≤ t := sum_nonneg fun i _ => np i
  by_cases empty : S = ∅
  · simp [empty,cost]
  have sp := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have term (i) (hi : i ∈ S) : p i - t/S.card ≤ p i * Real.log (S.card*p i/t) := by
    rcases (np i).eq_or_lt with e|e
    · rw [← e, zero_mul]
      exact sub_nonpos.mpr (by positivity)
    have tp : 0 < t := e.trans_le (single_le_sum (fun j _ => np j) hi)
    have h := Real.log_le_sub_one_of_pos (show 0 < ((S.card:ℝ)*p i/t)⁻¹ by positivity)
    rw [Real.log_inv] at h
    have eq : p i * ((S.card:ℝ)*p i/t)⁻¹ = t/S.card := by field_simp
    linarith only [eq,mul_le_mul_of_nonneg_left h e.le]
  have g := sum_le_sum term
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (S.card:ℝ) ≠ 0)] at g
  exact (sub_self t).symm.le.trans g

lemma cost_ceil (S : Pool n) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) :
    cost S p ≤ (∑ i ∈ S, p i) * ((S.card:ℝ) - 1) := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rcases (np i).eq_or_lt with e|e
  · rw [← e, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ e.le
  have sp := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have tp := single_le_sum (s:=S) (f:=p) (fun j _ => np j) hi
  have t := e.trans_le tp
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans
    (sub_le_sub (by rw [div_le_iff₀ t]; exact mul_le_mul_of_nonneg_left tp (by positivity)) le_rfl)
end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {n : ℕ}

lemma comp {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (c : Fin n → Fin 5)
      (large : ∀ u, 2*b ≤ frac c u univ)
      (R : Pool n) (_ : R.Nonempty) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i),
      cost R p ≤ K * (∑ e, cost (edge c e R) p) + (∑ i ∈ R, p i) * (drift c R / b^6) := by
  obtain ⟨K,kn,h⟩ := balanced hb
  refine ⟨K,kn,?_⟩
  intro n c large R hr p np
  have r1 : 0 ≤ (R.card:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast card_pos.mpr hr)
  have ps := sum_nonneg (s:=R) (fun i _ => np i)
  by_cases all : ∀ u, b ≤ frac c u R
  · refine (h c R p np all).trans (le_add_of_nonneg_right ?_)
    have nn : 0 ≤ drift c R := mul_nonneg r1 (sum_nonneg fun _ _ => by positivity)
    positivity
  push Not at all
  obtain ⟨u,hu⟩ := all
  have bad : (R.card:ℝ) - 1 ≤ drift c R / b^6 := by
    rw [le_div_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ r1
    refine le_trans ?_ (single_le_sum (f := fun v => (frac c v R - frac c v univ)^6)
      (fun _ _ => by positivity) (mem_univ u))
    rw [← neg_sub (frac c u univ) (frac c u R), (by decide : Even 6).neg_pow]
    exact pow_le_pow_left₀ hb.le (by linarith only [large u,hu]) _
  refine (cost_ceil R p np).trans ((mul_le_mul_of_nonneg_left bad ps).trans ?_)
  exact le_add_of_nonneg_left (mul_nonneg kn (sum_nonneg fun e _ => cost_floor _ _ np))

-- A row is a map from labels to slots. All unrevealed labels use exactly R.
def Live (A : Fam n) (I R : Pool n) : Prop :=
  (∀ w ∈ A, ∀ j, j ∈ I ↔ w j ∈ R) ∧
  (∀ w ∈ A, ∀ v ∈ A, ∀ j ∉ I, w j = v j) ∧ I.card = R.card

lemma Live.next {A : Fam n} {I R : Pool n} (h : Live A I R) {j i} (hj : j ∈ I) (hi : i ∈ R) :
    Live (child A j i) (I.erase j) (R.erase i) := by
  refine ⟨?_,?_,by rw [card_erase_of_mem hj, card_erase_of_mem hi,h.2.2]⟩
  · intro w hw k
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    rw [mem_erase,mem_erase,h.1 _ hw k,← e]
    simp only [ne_eq, w.injective.eq_iff]
  intro w hw v hv k hk
  obtain ⟨hw,e⟩ := mem_filter.mp hw
  obtain ⟨hv,f⟩ := mem_filter.mp hv
  by_cases eq : k = j
  · subst k; exact e.trans f.symm
  exact h.2.1 w hw v hv k fun t => hk (mem_erase.mpr ⟨eq,t⟩)

lemma Live.empty {A : Fam n} {I R : Pool n} (h : Live A I R) (zero : I = ∅)
    (U : Pool n) : fullInfo A R = 0 ∧ info A U R = 0 := by
  have r0 : R = ∅ := card_eq_zero.mp (by rw [← h.2.2, zero, card_empty])
  by_cases e : A = ∅
  · simp [e,fullInfo,info]
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr e
  have a : A = {w} := by
    ext v
    rw [mem_singleton]
    exact ⟨fun hv => Equiv.ext (fun i => h.2.1 v hv w hw i (by simp [zero])), fun eq => eq ▸ hw⟩
  have only : slab {w} U w = {w} := by
    ext v
    simp [slab]
    rintro rfl i hi
    rfl
  simp [a,r0,fullInfo,info,only]

lemma Live.pick {A : Fam n} {I R : Pool n} (h : Live A I R)
    (hn : I.Nonempty) (V : Pool n → ℝ) (d : ℝ)
    (hd : R.card * d + (∑ i ∈ R, V (R.erase i)) ≤ (R.card:ℝ) * V R) :
    ∃ j ∈ I, (A.card:ℝ) * d + (∑ i ∈ R, count A j i * V (R.erase i)) ≤ (A.card:ℝ) * V R := by
  let f (j : Fin n) := ∑ i ∈ R, count A j i * V (R.erase i)
  have each (j : Fin n) (hj : j ∈ I) : f j = ∑ w ∈ A, V (R.erase (w j)) := by
    simpa only [f,count,child,sum_const,nsmul_eq_mul] using
      (sum_fiberwise_of_maps_to' (g:=fun w : Word n => w j)
        (fun w hw => (h.1 w hw j).mp hj) (fun i => V (R.erase i)))
  have tot : (∑ j ∈ I, f j) = (A.card:ℝ) * (∑ i ∈ R, V (R.erase i)) := by
    rw [sum_congr rfl each,sum_comm]
    have row (w : Word n) (hw : w ∈ A) :
        (∑ j ∈ I, V (R.erase (w j))) = ∑ i ∈ R, V (R.erase i) :=
      sum_equiv w (h.1 w hw) (fun _ _ => rfl)
    rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
  obtain ⟨j,hj,best⟩ := exists_min_image I f hn
  have low := sum_le_sum best
  rw [sum_const,nsmul_eq_mul,h.2.2,tot] at low
  have pos : (0:ℝ) < R.card := by rw [← h.2.2]; exact_mod_cast card_pos.mpr hn
  refine ⟨j,hj,?_⟩
  change (A.card:ℝ)*d + f j ≤ _
  apply le_of_mul_le_mul_left _ pos
  linarith only [low,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) A.card)]
end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {n : ℕ}

def bill (A : Fam n) (R : Pool n) (c : Fin n → Fin 5) :=
  ∑ e : Fin 4, info A (edge c e univ) R

lemma bill_step (A : Fam n) (R : Pool n) (c : Fin n → Fin 5) (j : Fin n)
    (ok : ∀ w ∈ A, w j ∈ R) :
    (∑ e, cost (edge c e R) (count A j)) +
      ∑ i ∈ R, bill (child A j i) (R.erase i) c ≤ bill A R c := by
  unfold bill
  rw [sum_comm (s:=R), ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have eq : edge c e R = R ∩ edge c e univ := by ext; simp [edge]
  rw [eq]
  exact info_bound A _ R j ok

lemma account {b K : ℝ} (hb : 0 < b) (kn : 0 ≤ K) (c : Fin n → Fin 5) (V : Pool n → ℝ)
    (compared : ∀ R : Pool n, R.Nonempty → ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) →
      cost R p ≤ K * (∑ e, cost (edge c e R) p) + (∑ i ∈ R, p i) * (drift c R / b^6))
    (empty : 0 ≤ V ∅)
    (paying : ∀ R : Pool n, R.Nonempty →
      R.card * drift c R + (∑ i ∈ R, V (R.erase i)) ≤ (R.card:ℝ) * V R)
    (A : Fam n) (I R : Pool n) (h : Live A I R) :
    fullInfo A R ≤ K * bill A R c + A.card * V R / b^6 := by
  induction I using Finset.strongInductionOn generalizing A R with
  | _ I ih =>
    by_cases e : I = ∅
    · have rz : R = ∅ := card_eq_zero.mp (by rw [← h.2.2,e,card_empty])
      have zero : bill A R c = 0 := sum_eq_zero fun _ _ => (h.empty e _).2
      rw [(h.empty e ∅).1,zero,mul_zero,zero_add,rz]
      positivity
    have hn := nonempty_iff_ne_empty.mpr e
    have hr := card_pos.mp (show 0 < R.card by rw [← h.2.2]; exact card_pos.mpr hn)
    obtain ⟨j,hj,choice⟩ := h.pick hn V _ (paying R hr)
    have ok (w) (hw : w ∈ A) := (h.1 w hw j).mp hj
    have cmp := compared R hr (count A j) (fun i => Nat.cast_nonneg _)
    rw [count_sum A R j ok] at cmp
    have sum := sum_le_sum (s:=R) fun i hi =>
      ih (I.erase j) (erase_ssubset hj) _ _ (h.next hj hi)
    simp only [sum_add_distrib,← mul_sum,← sum_div] at sum
    unfold count at choice
    have pay' := div_le_div_of_nonneg_right choice (show 0 ≤ b^6 by positivity)
    have bill' := mul_le_mul_of_nonneg_left (bill_step A R c j ok) kn
    rw [split_full A R j ok]
    rw [← mul_div_assoc] at cmp
    rw [add_div] at pay'
    linarith only [sum,pay',cmp,bill']

lemma bill_bound {γ : ℝ} (gp : 0 < γ) (A : Fam n) (c : Fin n → Fin 5)
    (rich : ∀ w ∈ A, ∀ e, γ * ((edge c e univ).card.factorial:ℝ) ≤
      (slab A (edge c e univ) w).card) :
    bill A univ c ≤ 4 * ((A.card:ℝ)*Real.log (1/γ)) := by
  have row (e : Fin 4) : info A (edge c e univ) univ ≤ (A.card:ℝ)*Real.log (1/γ) := by
    have const : (A.card:ℝ) * Real.log (1/γ) = ∑ _w ∈ A, Real.log (1/γ) := by
      rw [sum_const,nsmul_eq_mul]
    rw [const]
    unfold info
    rw [univ_inter]
    refine sum_le_sum fun w hw => ?_
    have h := rich w hw e
    have fp := Nat.factorial_pos (edge c e univ).card
    have mp := (show 0 < γ * ((edge c e univ).card.factorial:ℝ) by positivity).trans_le h
    apply Real.log_le_log (by positivity)
    rwa [div_le_div_iff₀ mp gp,one_mul,mul_comm]
  simpa only [bill,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using (sum_le_sum (s:=univ) (fun e _ => row e))

end
end UFourGaps

open UFourGaps

theorem ulam_block_density {b γ : ℝ} (hb : 0 < b) (hg : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (c : Fin n → Fin 5)
      (_ : ∀ u, 2*b ≤ frac c u univ) (A : Fam n) (_ : A.Nonempty),
      (∀ w ∈ A, ∀ e, γ * ((edge c e univ).card.factorial:ℝ) ≤
        (slab A (edge c e univ) w).card) → δ * (n.factorial:ℝ) ≤ A.card := by
  obtain ⟨K,kn,compare⟩ := comp hb
  obtain ⟨C,cn,potential⟩ := pay
  let B := 4*K*Real.log (1/γ) + C / b^6
  refine ⟨1 / Real.exp B, by positivity,?_⟩
  intro n c large A non rich
  obtain ⟨V,init,empty,next⟩ := potential c
  have h : Live A univ univ := ⟨by simp,by simp,rfl⟩
  have red := account hb kn c V (compare c large) empty next A _ _ h
  have l := mul_le_mul_of_nonneg_left (bill_bound hg A c rich) kn
  have r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left init
    (Nat.cast_nonneg (α:=ℝ) A.card)) (show (0:ℝ) ≤ b^6 by positivity)
  unfold fullInfo at red
  rw [card_univ,Fintype.card_fin] at red
  have ap := card_pos.mpr non
  have bound : Real.log ((n.factorial:ℝ)/A.card) ≤ B := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by positivity)
    unfold B
    simp only [div_eq_mul_inv] at red r l ⊢
    linarith only [l,r,red]
  have fp := Nat.factorial_pos n
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)] at bound
  rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
