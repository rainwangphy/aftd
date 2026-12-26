import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# multislope_one_cut_phase_bound

Topic: online_algorithms   Node: 524a29311be5

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate was also obtained in Theorem 1.4 of https://research.luminaryoddities.org/LO-2026-0497/v/1 (doi:10.5281/zenodo.25029969). This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

For M≥1, cut s and 0≤δ≤1/100, take the M phases of the unit grid translated by s and stretched by 1+δ to the left of s. Every phase increases strictly and covers the line. It admits a nonnegative potential increasing by at least the exponential of each next endpoint. At each x the sum of potentials at the first endpoints strictly above x is at most M exp(x) times exp(1)+10δ²+10/M, with δ/10 subtracted from this factor for s≤x<s+1.
-/

namespace SkiPhase
noncomputable def grid (M : ℕ) (s δ : ℝ) (i : Fin M) (k : ℤ) : ℝ :=
  s + min ((1+δ) * ((k:ℝ) + (i:ℝ)/M)) ((k:ℝ) + (i:ℝ)/M)

theorem ranking {M : ℕ} (hM : 0 < M) {s a x : ℝ} (ha : 0 < a) (k : Fin M → ℤ)
    (hk : ∀ i, s + a * ((k i : ℝ) + (i:ℝ) / M) ≤ x ∧ x < s + a * ((k i : ℝ) + (i:ℝ) / M + 1)) :
    ∃ r : Equiv.Perm (Fin M), ∀ i,
      (r i : ℝ) ≤ (x - (s + a * ((k i : ℝ) + (i:ℝ) / M))) * M / a ∧
      (x - (s + a * ((k i : ℝ) + (i:ℝ) / M))) * M / a < (r i : ℝ) + 1 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  let d := fun i => (x - (s + a * ((k i : ℝ) + (i:ℝ) / M))) * M / a
  have h0 (i) : 0 ≤ d i :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hk i).1) hM'.le) ha.le
  have h1 (i) : d i < M := by
    apply (div_lt_iff₀ ha).2
    rw [mul_comm (M:ℝ)]
    exact mul_lt_mul_of_pos_right (by linarith [(hk i).2]) hM'
  let r : Fin M → Fin M := fun i => ⟨⌊d i⌋₊, (Nat.floor_lt (h0 i)).mpr (h1 i)⟩
  have hr (i) : (r i : ℝ) ≤ d i ∧ d i < (r i : ℝ) + 1 :=
    ⟨Nat.floor_le (h0 i), Nat.lt_floor_add_one _⟩
  have hd (i) : d i = (x-s) * M / a - k i * (M:ℝ) - i := by
    dsimp only [d]
    field_simp
    ring
  have ht {i j} (h : r i = r j) : d i < d j + 1 := by
    have hi := (hr i).2
    rw [h] at hi
    exact hi.trans_le (add_le_add_left (hr j).1 _)
  have hle {i j} (h : r i = r j) : k j ≤ k i := by
    by_contra! h'
    have hk' : (k i:ℝ) + 1 ≤ k j := by exact_mod_cast (show k i + 1 ≤ k j by omega)
    have hi : (i:ℝ) + 1 ≤ M := by exact_mod_cast (show i.val + 1 ≤ M by omega)
    have hj : (0:ℝ) ≤ j := by positivity
    have hd' := ht h
    rw [hd, hd] at hd'
    linarith only [hd', hi, hj, mul_le_mul_of_nonneg_right hk' hM'.le]
  have hrle {i j} (h : r i = r j) : j ≤ i := by
    have he := le_antisymm (hle h) (hle h.symm)
    have hd' := ht h
    rw [hd, hd, he] at hd'
    by_contra! h'
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i.val + 1 ≤ j.val from h')
    linarith
  have hrinj : Function.Injective r := fun _ _ h => le_antisymm (hrle h.symm) (hrle h)
  exact ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hrinj), hr⟩

noncomputable def geom (a y : ℝ) : ℝ := Real.exp y / (1 - Real.exp (-a))

theorem denom {a : ℝ} (ha : 0 < a) : 0 < 1 - Real.exp (-a) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))

theorem uniform {M : ℕ} (hM : 0 < M) {s a x : ℝ} (ha : 0 < a) (k : Fin M → ℤ)
    (hk : ∀ i, s + a * ((k i : ℝ) + (i:ℝ) / M) ≤ x ∧ x < s + a * ((k i : ℝ) + (i:ℝ) / M + 1)) :
    (∑ i, geom a (s + a * ((k i : ℝ) + (i:ℝ) / M + 1))) ≤
      Real.exp (x+a) * (1 + M / a) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨r,hr⟩ := ranking hM ha k hk
  let q := Real.exp (-(a / M))
  have hq : 0 < 1 - q := denom (by positivity)
  have hqM : q ^ M = Real.exp (-a) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hab : 1 ≤ (1 + M / a) * (1 - q) := by
    have h : q * (a / M + 1) ≤ 1 := by
      dsimp only [q]
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact Real.add_one_le_exp _
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (M:ℝ) / a by positivity)
    field_simp at h' ⊢
    linarith
  calc
    _ ≤ ∑ i, geom a (x+a) * q ^ (r i).val := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      dsimp only [geom, q]
      rw [← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ (denom ha).le
      apply Real.exp_le_exp.mpr
      have hi := (le_div_iff₀ ha).mp (hr i).1
      field_simp at hi ⊢
      linarith
    _ = geom a (x+a) * (∑ j ∈ Finset.range M, q ^ j) := by
      rw [← Finset.mul_sum, Equiv.sum_comp r (fun j => q ^ j.val), Fin.sum_univ_eq_sum_range]
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ hq
      rw [mul_assoc, geom_sum_mul_neg, hqM, geom, div_mul_cancel₀ _ (denom ha).ne', mul_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hab


theorem exp_step {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100) :
    Real.exp (1+δ) ≤ 14/5 ∧ Real.exp (1+δ) / (1+δ) ≤ Real.exp 1 + 10*δ^2 := by
  have hb : Real.exp δ ≤ 1 + δ + δ^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_nonneg h0]; linarith)
    linarith [le_abs_self (Real.exp δ - 1 - δ)]
  rw [Real.exp_add]
  constructor
  · have hc : Real.exp δ ≤ 102/100 := by nlinarith
    have he : Real.exp 1 ≤ 68/25 := by linarith [Real.exp_one_lt_d9]
    exact (mul_le_mul he hc (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  · apply (div_le_iff₀ (by positivity : 0 < 1 + δ)).mpr
    linarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos 1).le,
      mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (sq_nonneg δ),
      mul_nonneg h0 (sq_nonneg δ), sq_nonneg δ]

theorem scaled {m δ : ℝ} (hm : 0 < m) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100) (x : ℝ) :
    Real.exp (x+(1+δ)) * (1 + m / (1+δ)) ≤
      m * Real.exp x * (Real.exp 1 + 10*δ^2 + 10/m) := by
  have ⟨he,hb⟩ := exp_step h0 h1
  rw [Real.exp_add]
  calc
    _ = Real.exp x * (Real.exp (1+δ) + m * (Real.exp (1+δ) / (1+δ))) := by ring
    _ ≤ Real.exp x * (10 + m * (Real.exp 1 + 10*δ^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (by linarith) (mul_le_mul_of_nonneg_left hb hm.le))
        (Real.exp_pos _).le
    _ = _ := by field_simp; ring

noncomputable def tail (a y : ℝ) : ℝ := Real.exp y / (Real.exp a - 1)

theorem decomp {a : ℝ} (ha : 0 < a) (y : ℝ) :
    geom a y = Real.exp y + tail a y := by
  have hp : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hd := denom ha
  dsimp only [geom, tail]
  rw [div_eq_iff hd.ne', Real.exp_neg]
  field_simp
  ring

theorem previous (a y : ℝ) : geom a (y-a) = tail a y := by
  dsimp only [geom, tail]
  rw [Real.exp_sub, Real.exp_neg, div_div, mul_sub, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

theorem step {a : ℝ} (ha : 0 < a) (y : ℝ) :
    geom a y + Real.exp (y+a) = geom a (y+a) := by
  rw [decomp ha (y+a), ← previous, add_sub_cancel_right, add_comm]

noncomputable def gain (s δ u : ℝ) : ℝ :=
  tail 1 (s+u) - tail (1+δ) (s+(1+δ)*u)

theorem gain_bound {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100) (s : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    Real.exp s * (3 * δ / 10) ≤ gain s δ u := by
  have he : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have ha : 0 < Real.exp (1+δ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hc : (Real.exp 1 - 1) * (Real.exp (1+δ) - 1) ≤ 10/3 := by
    have he' : Real.exp 1 - 1 ≤ 7/4 := by linarith [Real.exp_one_lt_d9]
    have ha' : Real.exp (1+δ) - 1 ≤ 9/5 := by linarith [(exp_step h0 h1).1]
    exact (mul_le_mul he' ha' ha.le (by norm_num)).trans (by norm_num)
  have ht : Real.exp (s+(1+δ)*u) ≤ Real.exp (s+u) * Real.exp δ := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hlow : 3 * δ / 10 ≤ (Real.exp δ - 1) / ((Real.exp 1 - 1) * (Real.exp (1+δ) - 1)) := by
    apply (le_div_iff₀ (mul_pos he ha)).mpr
    linarith only [Real.add_one_le_exp δ, mul_le_mul_of_nonneg_left hc h0]
  calc
    _ ≤ Real.exp (s+u) * ((Real.exp δ - 1) / ((Real.exp 1 - 1) * (Real.exp (1+δ) - 1))) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hlow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (s+u) / (Real.exp 1 - 1) -
        Real.exp (s+u) * Real.exp δ / (Real.exp (1+δ) - 1) := by
      field_simp
      rw [Real.exp_add 1]
      ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right ht ha.le) _


theorem grids_mono {M : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (s : ℝ) (i : Fin M) :
    StrictMono (grid M s δ i) := by
  intro k j h
  have hk : (k:ℝ) < j := by exact_mod_cast h
  have hu := add_lt_add_left hk ((i:ℝ)/M)
  apply add_lt_add_right
  exact lt_min ((min_le_left _ _).trans_lt (mul_lt_mul_of_pos_left hu (by positivity)))
    ((min_le_right _ _).trans_lt hu)

theorem before {s δ x u : ℝ} (h0 : 0 ≤ δ) (hx : x < s) :
    s + min ((1+δ)*u) u ≤ x ↔ s + (1+δ)*u ≤ x := by
  constructor
  · intro h
    by_cases hu : u ≤ 0
    · rwa [min_eq_left (by nlinarith : (1+δ)*u ≤ u)] at h
    · rw [min_eq_right (by nlinarith : u ≤ (1+δ)*u)] at h
      linarith
  · intro h
    exact le_trans (add_le_add_right (min_le_left _ _) _) h

theorem after {s δ x u : ℝ} (h0 : 0 ≤ δ) (hx : s ≤ x) :
    s + min ((1+δ)*u) u ≤ x ↔ s + 1*u ≤ x := by
  rw [one_mul]
  constructor
  · intro h
    by_cases hu : u ≤ 0
    · linarith
    · rwa [min_eq_right (by nlinarith : u ≤ (1+δ)*u)] at h
  · intro h
    exact le_trans (add_le_add_right (min_le_right _ _) _) h

theorem interval_iff {M : ℕ} {s δ x a : ℝ}
    (he : ∀ u : ℝ, s + min ((1+δ)*u) u ≤ x ↔ s + a*u ≤ x)
    (i : Fin M) (k : ℤ) :
    grid M s δ i k ≤ x ∧ x < grid M s δ i (k+1) ↔
    s + a * ((k : ℝ) + (i:ℝ) / M) ≤ x ∧ x < s + a * ((k : ℝ) + (i:ℝ) / M + 1) := by
  dsimp only [grid]
  push_cast
  rw [he, add_right_comm (k:ℝ) 1, ← not_le, he, not_le]

theorem grids_cover {M : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (s : ℝ) (i : Fin M) (x : ℝ) :
    ∃ k : ℤ, grid M s δ i k ≤ x ∧ x < grid M s δ i (k+1) := by
  have h (a : ℝ) (ha : 0 < a)
      (he : ∀ u : ℝ, s + min ((1+δ)*u) u ≤ x ↔ s + a*u ≤ x) :
      ∃ k : ℤ, grid M s δ i k ≤ x ∧ x < grid M s δ i (k+1) := by
    let z := (x-s)/a - (i:ℝ)/M
    refine ⟨⌊z⌋, (interval_iff he i _).mpr ?_⟩
    have hu := (le_div_iff₀ ha).mp (le_sub_iff_add_le.mp (Int.floor_le z))
    have hv := (div_lt_iff₀ ha).mp (sub_lt_iff_lt_add.mp (Int.lt_floor_add_one z))
    constructor <;> linarith
  rcases lt_or_ge x s with hx|hx
  · exact h (1+δ) (by positivity) fun _ => before h0 hx
  · exact h 1 one_pos fun _ => after h0 hx


noncomputable def bank (s δ u : ℝ) (k : ℤ) : ℝ :=
  if k < 0 then geom (1+δ) (s + (1+δ) * ((k:ℝ) + u))
  else geom 1 (s + ((k:ℝ) + u)) - gain s δ u

theorem bank_zero (s δ u : ℝ) :
    bank s δ u 0 = Real.exp (s+u) + tail (1+δ) (s+(1+δ)*u) := by
  simp only [bank, lt_self_iff_false, ↓reduceIte, Int.cast_zero, zero_add, gain, decomp one_pos]
  ring

theorem bank_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (s u : ℝ) (k : ℤ) : 0 ≤ bank s δ u k := by
  have ha : 0 < 1+δ := by positivity
  by_cases hk : k < 0
  · rw [bank, if_pos hk]
    exact div_nonneg (Real.exp_pos _).le (denom ha).le
  · have hp : 0 < Real.exp (1+δ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
    have hb : 0 ≤ bank s δ u 0 := by
      rw [bank_zero]
      exact add_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hp.le)
    apply hb.trans
    rw [bank, if_neg (lt_irrefl 0), bank, if_neg hk]
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (denom one_pos).le
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [show (0:ℝ) ≤ k by exact_mod_cast le_of_not_gt hk]

theorem bank_step {δ : ℝ} (h0 : 0 ≤ δ) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) (hv : u < 1) (k : ℤ) :
    bank s δ u k + Real.exp (s + min ((1+δ) * (((k+1:ℤ):ℝ) + u)) (((k+1:ℤ):ℝ) + u))
      = bank s δ u (k+1) := by
  have ha : 0 < 1+δ := by positivity
  rcases lt_trichotomy (k+1) 0 with hk|hk|hk
  · have hk' : ((k+1:ℤ):ℝ) + u ≤ 0 := by
      have : ((k+1:ℤ):ℝ) ≤ -1 := by exact_mod_cast (show k+1 ≤ -1 by omega)
      linarith
    rw [bank, if_pos (show k < 0 by omega), bank, if_pos hk, min_eq_left (by nlinarith)]
    rw [show s + (1+δ) * (((k+1:ℤ):ℝ) + u) = (s + (1+δ) * ((k:ℝ) + u)) + (1+δ) by
      push_cast; ring]
    exact step ha _
  · rw [hk, bank_zero, Int.cast_zero, zero_add, min_eq_right (by nlinarith),
      bank, if_pos (show k < 0 by omega),
      show s + (1+δ) * ((k:ℝ) + u) = (s+(1+δ)*u)-(1+δ) by
        rw [show k = -1 by omega]; push_cast; ring, previous, add_comm]
  · have hk' : 0 ≤ ((k+1:ℤ):ℝ) + u :=
      add_nonneg (by exact_mod_cast hk.le) hu
    rw [bank, if_neg (show ¬ k < 0 by omega), bank, if_neg (not_lt.mpr hk.le),
      min_eq_right (by nlinarith),
      show s + (((k+1:ℤ):ℝ) + u) = (s + ((k:ℝ) + u)) + 1 by push_cast; ring,
      sub_add_eq_add_sub, step one_pos]

theorem bank_before {s δ u x : ℝ} (h0 : 0 ≤ δ) (hu : 0 ≤ u)
    (hx : x < s) {k : ℤ} (hk : s + (1+δ) * ((k:ℝ) + u) ≤ x) :
    bank s δ u (k+1) ≤ geom (1+δ) (s + (1+δ) * ((k:ℝ) + u + 1)) := by
  have ha : 0 < 1+δ := by positivity
  have hk' : k < 0 := by
    by_contra! h
    have hk0 : 0 ≤ (k:ℝ) := by exact_mod_cast h
    linarith [mul_nonneg ha.le (add_nonneg hk0 hu)]
  by_cases ht : k+1 < 0
  · rw [bank, if_pos ht]
    push_cast
    rw [add_right_comm (k:ℝ) 1]
  · rw [show k+1 = 0 by omega, show k = -1 by omega, bank_zero]
    push_cast
    rw [show -(1:ℝ) + u + 1 = u by ring, decomp ha]
    exact add_le_add_left (Real.exp_le_exp.mpr (by nlinarith)) _

theorem bank_after {s δ u x : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100)
    (hu : 0 ≤ u) (hv : u < 1) (hx : s ≤ x) {k : ℤ}
    (hk : x < s + 1 * ((k:ℝ) + u + 1)) :
    bank s δ u (k+1) ≤ geom 1 (s + 1 * ((k:ℝ) + u + 1)) -
      Real.exp x * (if s ≤ x ∧ x < s+1 then δ/10 else 0) := by
  have hk' : ¬ k + 1 < 0 := by
    intro h
    have : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    linarith
  rw [bank, if_neg hk', one_mul]
  push_cast
  rw [add_right_comm (k:ℝ) 1]
  apply sub_le_sub_left
  apply le_trans _ (gain_bound h0 h1 s hu hv.le)
  split
  · rename_i h
    have h' : Real.exp x ≤ Real.exp s * 3 := by
      apply (Real.exp_le_exp.mpr h.2.le).trans
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right h' h0]
  · rw [mul_zero]
    positivity

theorem phase {M : ℕ} (hM : 0 < M) (s δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100) :
    ∃ p : Fin M → ℤ → ℝ, (∀ i, StrictMono (grid M s δ i)) ∧
      (∀ i x, ∃ k : ℤ, grid M s δ i k ≤ x ∧ x < grid M s δ i (k+1)) ∧
      (∀ i k, 0 ≤ p i k) ∧
      (∀ i k, p i k + Real.exp (grid M s δ i (k+1)) ≤ p i (k+1)) ∧
      ∀ (x : ℝ) (k : Fin M → ℤ), (∀ i, grid M s δ i (k i) ≤ x ∧ x < grid M s δ i (k i+1)) →
        (∑ i, p i (k i+1)) ≤ (M : ℝ) * Real.exp x *
          (Real.exp 1 + 10*δ^2 + 10/M - (if s ≤ x ∧ x < s+1 then δ/10 else 0)) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hu (i : Fin M) : 0 ≤ (i:ℝ) / M := by positivity
  have hv (i : Fin M) : (i:ℝ) / M < 1 := (div_lt_one hM').mpr (by exact_mod_cast i.isLt)
  refine ⟨fun i => bank s δ ((i:ℝ)/M), grids_mono h0 s, grids_cover h0 s,
    fun i => bank_nonneg h0 s _, fun i k => (bank_step h0 s (hu i) (hv i) k).le, ?_⟩
  intro x k hk
  rcases lt_or_ge x s with hx|hx
  · have hi := fun i => (interval_iff (fun _ => before h0 hx) i _).mp (hk i)
    rw [if_neg (by exact fun h => hx.not_ge h.1), sub_zero]
    exact (Finset.sum_le_sum (fun i _ => bank_before h0 (hu i) hx (hi i).1)).trans
      ((uniform hM (by positivity) k hi).trans (scaled hM' h0 h1 x))
  · have hi := fun i => (interval_iff (fun _ => after h0 hx) i _).mp (hk i)
    have hbase := (uniform hM one_pos k hi).trans
      (show Real.exp (x+1) * (1 + (M:ℝ) / 1) ≤
       (M:ℝ) * Real.exp x * (Real.exp 1 + 10/M) by
         simpa using scaled hM' (le_refl 0) (by norm_num) x)
    apply le_trans (Finset.sum_le_sum (fun i _ => bank_after h0 h1 (hu i) (hv i) hx (hi i).2))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hbase, mul_nonneg (mul_pos hM' (Real.exp_pos x)).le (sq_nonneg δ)]

end SkiPhase

theorem multislope_one_cut_phase_bound {M : ℕ} (hM : 0 < M) (s δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100) :
    ∃ p : Fin M → ℤ → ℝ, (∀ i, StrictMono (SkiPhase.grid M s δ i)) ∧
      (∀ i x, ∃ k : ℤ, SkiPhase.grid M s δ i k ≤ x ∧ x < SkiPhase.grid M s δ i (k+1)) ∧
      (∀ i k, 0 ≤ p i k) ∧
      (∀ i k, p i k + Real.exp (SkiPhase.grid M s δ i (k+1)) ≤ p i (k+1)) ∧
      ∀ (x : ℝ) (k : Fin M → ℤ), (∀ i, SkiPhase.grid M s δ i (k i) ≤ x ∧ x < SkiPhase.grid M s δ i (k i+1)) →
        (∑ i, p i (k i+1)) ≤ (M : ℝ) * Real.exp x *
          (Real.exp 1 + 10*δ^2 + 10/M - (if s ≤ x ∧ x < s+1 then δ/10 else 0)) := by
  exact SkiPhase.phase hM s δ h0 h1
