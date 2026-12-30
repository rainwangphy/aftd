import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.NecklaceSlotRebalancing
import AFTD.Kb.GameTheoryEconomics.NecklaceFairRoundingDiscrepancy

/-!
# necklace_quadratic_rounding

Topic: fair_division   Node: be8255d9b855

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Question 6.1. Tradeoff between support and discrepancy, used in the quadratic EF1 allowance.

Suppose n beads in k colors have values between zero and M with M nonnegative. A nonnegative fractional assignment x to t recipients with unit column sums has integer quotas q(c) of every color in every row and equal total value u in each row. Then there is an integral assignment meeting all the same color quotas with pairwise absolute differences in total value at most 2M. Outside a set of at most t(t−1) beads the selected row for every bead has a strictly positive entry in x at that bead.
-/

set_option maxHeartbeats 800000

namespace NeckMix
open Finset NecklacePivot
noncomputable section

variable {n k t : ℕ}

/-- Each mixed column contributes at least two sites to the row count. -/
lemma mixed_bound {color : Fin n → Fin k} {q : Fin k → ℕ} {v : Fin n → ℝ}
    {u : ℝ} {y : Shares t n} (hy : 0 ≤ y) (h : Fits color q v u y)
    (hf : ∀ i, (hot y i).card ≤ 2 * (t - 1)) :
    ((mixed y).image Prod.snd).card ≤ t * (t - 1) := by
  by_cases hm : mixed y = ∅
  · simp [hm]
  obtain ⟨e, _⟩ := Finset.nonempty_iff_ne_empty.mpr hm
  have low := (degree e.1 hy h).1
  have high : (mixed y).card ≤ 2 * (t * (t - 1)) := by
    calc
      _ = ∑ i : Fin t, (hot y i).card := by
        simp only [mixed, hot, Site, Finset.card_filter, Fintype.sum_prod_type]
      _ ≤ ∑ _i : Fin t, 2 * (t - 1) := sum_le_sum fun i _ => hf i
      _ = 2 * (t * (t - 1)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_left_comm _ _ _
  omega

lemma fixed_off {y : Shares t n} {σ : Fin n → Fin t} (hy : 0 ≤ y)
    (hcol : ∀ b, ∑ i, y (i,b) = 1) (hs : ∀ b, 0 < y (σ b,b))
    (i : Fin t) (b : Fin n) (hb : b ∉ (mixed y).image Prod.snd) :
    y (i,b) = if σ b = i then 1 else 0 := by
  have one : y (σ b,b) = 1 := by
    refine le_antisymm (unit_bound hy hcol _ _) (le_of_not_gt fun lt => hb ?_)
    exact mem_image.mpr ⟨(σ b,b), mem_filter.mpr ⟨mem_univ _, hs b, lt⟩, rfl⟩
  by_cases hi : σ b = i
  · rw [if_pos hi, ← hi]
    exact one
  · rw [if_neg hi]
    have pair : y (σ b,b) + y (i,b) ≤ ∑ j, y (j,b) := by
      calc
        _ = ∑ j ∈ ({σ b, i} : Finset (Fin t)), y (j,b) := by simp [hi]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hy (j,b))
    refine le_antisymm ?_ (hy (i,b))
    linarith only [pair, one, hcol b]

/-- Mixed beads share a key for each color. Every other bead has a private key. -/
def key (color : Fin n → Fin k) (G : Finset (Fin n)) (b : Fin n) : Fin k ⊕ Fin n :=
  if b ∈ G then Sum.inl (color b) else Sum.inr b

lemma key_color (color : Fin n → Fin k) (G : Finset (Fin n)) (b : Fin n) :
    Sum.elim id color (key color G b) = color b := by
  unfold key
  split <;> rfl

def bin (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t) (i : Fin t) (a : Fin k ⊕ Fin n) :=
  (bundle_of σ i).filter fun s => g s = a

lemma tally {α : Type} [DecidableEq α] (g : Fin n → α) (σ : Fin n → Fin t)
    (i : Fin t) (a : α) :
    (∑ b ∈ univ.filter (fun b => g b = a), if σ b = i then (1 : ℝ) else 0) =
      (((bundle_of σ i).filter (fun b => g b = a)).card : ℝ) := by
  unfold bundle_of
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Finset.filter_comm]

/-- The signed difference vanishes outside G, so the color equations restrict to G. -/
lemma key_mass (color : Fin n → Fin k) (q : Fin k → ℕ)
    (G : Finset (Fin n)) (σ : Fin n → Fin t) (y : Fin t → Fin n → ℝ)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), y i b = q c)
    (hc : ∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c)
    (hf : ∀ i b, b ∉ G → y i b = if σ b = i then 1 else 0)
    (i : Fin t) (a : Fin k ⊕ Fin n) :
    (∑ b ∈ univ.filter (fun b => key color G b = a), y i b) =
      ((bin (key color G) σ i a).card : ℝ) := by
  let d (b : Fin n) := y i b - (if σ b = i then (1 : ℝ) else 0)
  have vanish (b : Fin n) (hb : b ∉ G) : d b = 0 := sub_eq_zero.mpr (hf i b hb)
  have hz : ∑ b ∈ univ.filter (fun b => key color G b = a), d b = 0 := by
    cases a with
    | inl c =>
      calc
        _ = ∑ b ∈ univ.filter (fun b => color b = c), d b := by
          rw [sum_filter, sum_filter]
          apply sum_congr rfl
          intro b _
          by_cases hb : b ∈ G
          · simp [key, hb]
          · simp [key, hb, vanish b hb]
        _ = 0 := by
          unfold d
          rw [sum_sub_distrib, hq, tally, hc, sub_self]
    | inr b =>
      apply sum_eq_zero
      intro s hs
      have eq := (mem_filter.mp hs).2
      apply vanish
      intro h
      simp [key, h] at eq
  unfold d at hz
  rw [sum_sub_distrib, sub_eq_zero, tally] at hz
  exact hz

/-- Spread the row's mass of each bead uniformly among its slots of the same key. -/
def blend (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t) (y : Fin t → Fin n → ℝ)
    (s b : Fin n) : ℝ :=
  if g b = g s then y (σ s) b / (bin g σ (σ s) (g s)).card else 0

lemma blend_row (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t) (y : Fin t → Fin n → ℝ)
    (hq : ∀ i a, (∑ b ∈ univ.filter (fun b => g b = a), y i b) = ((bin g σ i a).card : ℝ))
    (s : Fin n) : ∑ b, blend g σ y s b = 1 := by
  have hs : s ∈ bin g σ (σ s) (g s) := by simp [bin, bundle_of]
  have hp : (0 : ℝ) < (bin g σ (σ s) (g s)).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨s, hs⟩)
  unfold blend
  rw [← sum_filter, ← Finset.sum_div, hq]
  exact div_self hp.ne'

lemma blend_bundle (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t)
    (y : Fin t → Fin n → ℝ) (hy : ∀ i b, 0 ≤ y i b)
    (hq : ∀ i a, (∑ b ∈ univ.filter (fun b => g b = a), y i b) = ((bin g σ i a).card : ℝ))
    (i : Fin t) (b : Fin n) : (∑ s ∈ bundle_of σ i, blend g σ y s b) = y i b := by
  calc
    _ = ∑ s ∈ bundle_of σ i,
          if g s = g b then y i b / (bin g σ i (g b)).card else 0 := by
      apply sum_congr rfl
      intro s hs
      have hi : σ s = i := (mem_filter.mp hs).2
      by_cases h : g s = g b
      · simp [blend, hi, h]
      · simp [blend, h, Ne.symm h]
    _ = ((bin g σ i (g b)).card : ℝ) * (y i b / (bin g σ i (g b)).card) := by
      unfold bin
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = y i b := by
      by_cases h : ((bin g σ i (g b)).card : ℝ) = 0
      · have hb : b ∈ univ.filter (fun j => g j = g b) := mem_filter.mpr ⟨mem_univ _, rfl⟩
        have le := single_le_sum (f := y i) (fun j _ => hy i j) hb
        rw [hq, h] at le
        rw [h, zero_mul]
        exact le_antisymm (hy i b) le
      · exact mul_div_cancel₀ _ h

lemma rebalance (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t) (v : Fin n → ℝ)
    (M u : ℝ) (hM : 0 ≤ M) (hv : ∀ b, 0 ≤ v b ∧ v b ≤ M) (y : Fin t → Fin n → ℝ)
    (hy : ∀ i b, 0 ≤ y i b) (hcol : ∀ b, ∑ i, y i b = 1)
    (hq : ∀ i a, (∑ b ∈ univ.filter (fun b => g b = a), y i b) = ((bin g σ i a).card : ℝ))
    (hval : ∀ i, ∑ b, v b * y i b = u) :
    ∃ e : Fin n ≃ Fin n, (∀ s, g s = g (e s)) ∧
      ∀ i, |(∑ b ∈ bundle_of (σ ∘ e.symm) i, v b) - u| ≤ M := by
  have hn (s b : Fin n) : 0 ≤ blend g σ y s b := by
    unfold blend
    split
    · exact div_nonneg (hy _ _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hg (s b : Fin n) (h : 0 < blend g σ y s b) : g s = g b := by
    by_contra ne
    simp [blend, Ne.symm ne] at h
  have mass := blend_bundle g σ y hy hq
  have hc (b : Fin n) : ∑ s, blend g σ y s b = 1 := by
    calc
      _ = ∑ i, ∑ s ∈ bundle_of σ i, blend g σ y s b :=
        (Finset.sum_fiberwise univ σ (fun s => blend g σ y s b)).symm
      _ = 1 := by simp only [mass, hcol]
  have value (i : Fin t) : ∑ s ∈ bundle_of σ i, ∑ b, blend g σ y s b * v b = u := by
    rw [sum_comm, ← hval i]
    apply sum_congr rfl
    intro b _
    rw [← sum_mul, mass, mul_comm]
  obtain ⟨e, he, hd⟩ := necklace_slot_rebalancing g σ v M hv (blend g σ y) hn
    (blend_row g σ y hq) hc hg hM
  refine ⟨e, he, fun i => ?_⟩
  have transport : (∑ s ∈ bundle_of σ i, v (e s)) =
      ∑ b ∈ bundle_of (σ ∘ e.symm) i, v b := by
    apply Finset.sum_equiv e
    · intro s
      simp [bundle_of]
    · intro s _
      rfl
  simpa only [transport, value] using hd i

end
end NeckMix

set_option maxHeartbeats 800000

open NecklacePivot Finset NeckMix in
theorem necklace_quadratic_rounding {n k t : ℕ} (color : Fin n → Fin k)
    (v : Fin n → ℝ) (q : Fin k → ℕ) (M u : ℝ) (hM : 0 ≤ M)
    (hv : ∀ b, 0 ≤ v b ∧ v b ≤ M)
    (x : Fin t → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hcol : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = q c)
    (hval : ∀ i, ∑ b, v b * x i b = u) :
    ∃ σ : Fin n → Fin t, (∃ G : Finset (Fin n), G.card ≤ t * (t - 1) ∧
      ∀ b, b ∉ G → 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i j, |(∑ b ∈ bundle_of σ i, v b) - (∑ b ∈ bundle_of σ j, v b)| ≤
        2 * M := by
  let X : Shares t n := fun e => x e.1 e.2
  have pos : 0 ≤ X := fun e => hx _ _
  have eq : Fits color q v u X := ⟨hcol, hq, hval⟩
  obtain ⟨y, py, ey, sy, fy⟩ := shrink pos eq
  let Y (i : Fin t) (b : Fin n) := y (i,b)
  let G := (mixed y).image Prod.snd
  obtain ⟨σ, hs, hc⟩ := necklace_quota_rounding q color Y (fun i b => py (i,b)) ey.1 ey.2.1
  have hk := key_mass color q G σ Y ey.2.1 hc (fixed_off (σ := σ) py ey.1 hs)
  obtain ⟨e, he, hd⟩ := rebalance (key color G) σ v M u hM hv Y
    (fun i b => py (i,b)) ey.1 hk ey.2.2
  refine ⟨σ ∘ e.symm, ⟨G, mixed_bound py ey fy, ?_⟩, ?_, ?_⟩
  · intro b hb
    have h := he (e.symm b)
    rw [Equiv.apply_symm_apply] at h
    have fixed : e.symm b = b := by
      by_cases he' : e.symm b ∈ G
      · simp [key, he', hb] at h
      · simpa [key, he', hb] using h
    rw [Function.comp_apply, fixed]
    have nz := mem_supp.mp (sy (mem_supp.mpr (show y (σ b,b) ≠ 0 from (hs b).ne')))
    exact lt_of_le_of_ne (hx _ _) (Ne.symm nz)
  · intro i c
    rw [← hc i c]
    symm
    apply Finset.card_equiv e
    intro b
    have same : color b = color (e b) := by
      simpa only [key_color] using congrArg (Sum.elim id color) (he b)
    simp [bundle_of, ← same]
  · intro i j
    have hi := hd i
    have hj := hd j
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith only [hi.1, hi.2, hj.1, hj.2, hM]
