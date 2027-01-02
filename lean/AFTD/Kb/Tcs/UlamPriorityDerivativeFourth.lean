import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamCellJumpCharge
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_priority_derivative_fourth

Topic: combinatorics   Node: c536c15a3983

Provenance: helper lemma. IN-3959. Toward ulam_three_regular_slices and ulam_three_bounded_cover for OP-4544. Finite product proof in state/campaigns/ulam_anticode_conjecture/resampling.md, replacing the argument of sweep.md. Uses ulam_trace_fourth (including its private conditional moment argument for the score cap), ulam_cell_smoothing and ulam_cell_jump_charge. Compare global hypercontractivity in arXiv:2307.01356.

For a real function f on a uniform finite product, fix r≥0 and write B_I for the conditional sum given I of squared centered components on sets S containing I with |S|≤r. Let M be the sum of the second moments of B_I over nonempty I with |I|≤r. Smooth f by independent resampling with retention s in [0,1]. For each coordinate subtract the conditional mean over that coordinate and project the difference to degree at most r. The sum of fourth moments of these projections over all coordinates is at most r·144^r·M.
-/

set_option maxHeartbeats 1600000
namespace UFilter
open UFans UPulse Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
def active (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) := (layer ι r).erase ∅

/-- Conditional sum of squared coefficients on supports of size at most r containing I. -/
def powerAt (r : ℕ) (F : Finset ι → (ι → A) → ℝ) (I : Finset ι) (x : ι → A) : ℝ :=
  ∑ S ∈ (layer ι r).filter (fun S => I ⊆ S), pin I (fun y => F S y ^ 2) x

def score (r : ℕ) (f : (ι → A) → ℝ) := powerAt r (Coord f)

/-- Sum of second moments of scores on nonempty sets of size at most r. -/
def mass (r : ℕ) (f : (ι → A) → ℝ) : ℝ :=
  ∑ I ∈ active ι r, 𝔼 x, score r f I x ^ 2

/-- Trigger when the score exceeds the upper threshold and the score on
every proper nonempty part is at most the lower threshold. -/
def mark (r : ℕ) (f : (ι → A) → ℝ) (l e : ℝ) (I : Finset ι) (x : ι → A) : ℝ := by
  classical
  exact if e < score r f I x ∧ ∀ J ∈ active ι r, J ⊂ I → score r f J x ≤ l then 1 else 0

/-- Expected number of sets with high score and no trigger on any subset. -/
def gap (r : ℕ) (f : (ι → A) → ℝ) (l e u : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ active ι r, 𝔼 x,
    if u < score r f I x ∧ (∀ J ∈ active ι r, J ⊆ I → mark r f l e J x = 0) then (1:ℝ) else 0

private def freq_atom (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) : ℝ :=
  Coord f S x ^ 2

private def freq_piece (f : (ι → A) → ℝ) (I S : Finset ι) (x : ι → A) : ℝ :=
  if I ⊆ S then pin I (freq_atom f S) x else 0

omit [Nonempty A] in
private lemma freq_pos (f : (ι → A) → ℝ) (I S : Finset ι) (x : ι → A) :
    0 ≤ freq_piece f I S x := by
  unfold freq_piece
  split
  · exact expect_nonneg fun _ _ => sq_nonneg _
  exact le_rfl

-- Coordinates outside the common support are averaged on their own side.
private lemma freq_inter (f : (ι → A) → ℝ) (S T : Finset ι) :
    (𝔼 x, freq_atom f S x * freq_atom f T x) =
      𝔼 x, freq_piece f (S ∩ T) S x * freq_piece f (S ∩ T) T x := by
  have keep (R : Finset ι) (x y : ι → A) :
      freq_atom f R (mix R x y) = freq_atom f R x := by
    rw [freq_atom, freq_atom, (clean f R).1]
  have hT : pin T (freq_atom f T) = freq_atom f T := by
    funext x
    simp only [pin, keep, Fintype.expect_const]
  have hST (x : ι → A) : pin S (freq_atom f T) x = pin (S ∩ T) (freq_atom f T) x := by
    simpa only [hT] using pin_pin S T (freq_atom f T) x
  simp only [freq_piece, if_pos (show S ∩ T ⊆ S from inter_subset_left),
    if_pos (show S ∩ T ⊆ T from inter_subset_right)]
  calc
    _ = 𝔼 x, freq_atom f T x * freq_atom f S x := by simp only [mul_comm]
    _ = 𝔼 x, pin S (freq_atom f T) x * freq_atom f S x :=
      (pin_sub S (keep S)).symm
    _ = 𝔼 x, freq_atom f S x * pin (S ∩ T) (freq_atom f T) x := by
      simp only [hST, mul_comm]
    _ = _ := (pin_sub (S ∩ T) (pin_stable (Subset.refl _) (freq_atom f T))).symm

omit [Nonempty A] in
private lemma freq_square (D : Finset (Finset ι)) (u : Finset ι → (ι → A) → ℝ) :
    (𝔼 x, (∑ S ∈ D, u S x)^2) =
      ∑ S ∈ D, ∑ T ∈ D, 𝔼 x, u S x * u T x := by
  simp only [sq, sum_mul, mul_sum, expect_sum_comm]
  rw [sum_comm]

-- For two supports containing i the intersection is active and contains i.
private lemma freq_cover (r : ℕ) (f : (ι → A) → ℝ) (i : ι) :
    (𝔼 x, (∑ S ∈ (layer ι r).filter (fun S => i ∈ S), freq_atom f S x)^2) ≤
      ∑ I ∈ (active ι r).filter (fun I => i ∈ I), 𝔼 x, score r f I x ^ 2 := by
  let D := (layer ι r).filter (fun S => i ∈ S)
  let E := (active ι r).filter (fun I => i ∈ I)
  rw [freq_square]
  calc
    _ ≤ ∑ S ∈ D, ∑ T ∈ D, ∑ I ∈ E,
        𝔼 x, freq_piece f I S x * freq_piece f I T x := by
      refine sum_le_sum fun S hS => sum_le_sum fun T hT => ?_
      have hi : i ∈ S ∩ T := mem_inter.mpr ⟨(mem_filter.mp hS).2, (mem_filter.mp hT).2⟩
      have hs : S.card ≤ r := (mem_filter.mp (mem_filter.mp hS).1).2
      have hI : S ∩ T ∈ E := by
        have ne : S ∩ T ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,hi⟩
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _,
          (card_le_card inter_subset_left).trans hs⟩⟩, hi⟩
      rw [freq_inter]
      exact single_le_sum (f := fun I => 𝔼 x, freq_piece f I S x * freq_piece f I T x)
        (fun I _ => expect_nonneg fun x _ => mul_nonneg (freq_pos _ _ _ _) (freq_pos _ _ _ _)) hI
    _ = ∑ I ∈ E, ∑ S ∈ D, ∑ T ∈ D,
        𝔼 x, freq_piece f I S x * freq_piece f I T x := by
      rw [sum_comm (s := E)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun I _ => ?_
      rw [← freq_square D (freq_piece f I)]
      refine expect_le_expect fun x _ => pow_le_pow_left₀ (sum_nonneg fun S _ => freq_pos f I S x) ?_ 2
      unfold score powerAt
      conv_rhs => rw [sum_filter]
      change _ ≤ ∑ S ∈ layer ι r, freq_piece f I S x
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => freq_pos _ _ _ _

private lemma freq_jump (r : ℕ) (f : (ι → A) → ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : ι) (x : ι → A) :
    (∑ S ∈ layer ι r, Coord (jump (smooth s f) (univ.erase i) i) S x ^ 2) ≤
      ∑ S ∈ (layer ι r).filter (fun S => i ∈ S), freq_atom f S x := by
  rw [sum_filter]
  refine sum_le_sum fun S _ => ?_
  rw [sp_jump_formula]
  split
  · rename_i h
    have hi : i ∈ S := by
      by_contra hn
      apply h.2
      intro j hj
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hj), mem_univ _⟩
    rw [if_pos hi, coord_smooth, mul_pow, freq_atom]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (pow_nonneg hs _) (pow_le_one₀ hs hs'))
  rw [show (0:ℝ)^2 = 0 by norm_num]
  split
  · exact sq_nonneg _
  exact le_rfl

omit [Nonempty A] in
private lemma freq_count (r : ℕ) (f : (ι → A) → ℝ) :
    (∑ i : ι, ∑ I ∈ (active ι r).filter (fun I => i ∈ I), 𝔼 x, score r f I x ^ 2) ≤
      (r : ℝ) * mass r f := by
  simp only [sum_filter]
  rw [sum_comm, mass, mul_sum]
  refine sum_le_sum fun I hI => ?_
  have le : I.card ≤ r := (mem_filter.mp (mem_erase.mp hI).2).2
  have eq : univ.filter (fun i => i ∈ I) = I := by ext i; simp
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (expect_nonneg fun _ _ => sq_nonneg _)

lemma sum_low_fourth (r : ℕ) (f : (ι → A) → ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∑ i : ι, 𝔼 x, Low r (jump (smooth s f) (univ.erase i) i) x ^ 4) ≤
      (r:ℝ) * 144^r * mass r f := by
  calc
    _ ≤ ∑ i : ι, (144:ℝ)^r *
        ∑ I ∈ (active ι r).filter (fun I => i ∈ I), 𝔼 x, score r f I x ^ 2 := by
      refine sum_le_sum fun i _ => (fourth_compare r _).trans ?_
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (freq_cover r f i)) (by positivity)
      refine expect_le_expect fun x _ => ?_
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (freq_jump r f hs hs' i x) 2
    _ ≤ (144:ℝ)^r * ((r:ℝ) * mass r f) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (freq_count r f) (by positivity)
    _ = _ := by ring


end
end UFilter

open scoped BigOperators

theorem ulam_priority_derivative_fourth {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] (r : ℕ) (f : (ι → A) → ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∑ i : ι, 𝔼 x, UFans.Low r (UPulse.jump (UPulse.smooth s f) (Finset.univ.erase i) i) x ^ 4) ≤
      (r:ℝ) * 144^r * UFilter.mass r f := by
  exact UFilter.sum_low_fourth r f hs hs'
