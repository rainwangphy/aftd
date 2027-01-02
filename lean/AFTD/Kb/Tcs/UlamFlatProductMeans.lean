import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFlatPriorityGrid
import AFTD.Kb.Tcs.UlamFlatRankTest
import AFTD.Kb.Tcs.UlamThreeRegularReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_flat_product_means

Topic: combinatorics   Node: 172d7e81278e

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/rectangles-3959.md and status-3959.md.

Let B and B′ be two nonempty permutation sets with subfamilies of conditional density at least 1/C satisfying the signed order test USlim.Flat on anchors S with budget K. On each independent priority grid count only distinct tuples sorting into the prescribed set and divide by its ordinary permutation density. Pair these two reference measures by a nonnegative weight W of total mass at least 17/20, each marginal obtained by integrating the weight against the other reference bounded by one on the grid. Suppose W is separately M-Lipschitz for the sum metric restricted to labels U. If l>0, |U minus S|+l≤K and 401 C² M |U| is at most both √l and half the smaller permutation density times √n, then the two subfamilies receive joint mass at least 3/(4C²).
-/

set_option maxHeartbeats 2000000
namespace UBox
open Finset USlim UBound UProbe
open scoped BigOperators
noncomputable section

variable {n q C K : ℕ} [NeZero n] [NeZero q]
  {S U : UBound.Pool n} {B F : UBound.Fam n} {w : UProbe.Grid n q → UBound.Word n} {M : ℝ}

def wt (B : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (z : UProbe.Grid n q) : ℝ :=
  if w z ∈ B then UProbe.ok z / UProbe.density B else 0

def avg (B : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (g : UProbe.Grid n q → ℝ) : ℝ :=
  𝔼 z, wt B w z * g z

def ind (F : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (z : UProbe.Grid n q) : ℝ :=
  if w z ∈ F then 1 else 0

def close (B F : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (U : UBound.Pool n) (M err a : ℝ) :=
  ∀ g : (Fin n → ℝ) → ℝ, UProbe.regular U M g →
    (∀ z, 0 ≤ g z) →
    a * avg B w (fun z => g (UProbe.priority z)) ≤
      avg B w (fun z => ind F w z * g (UProbe.priority z)) + err

def tame (B : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (V : UBound.Pool n) (M : ℝ)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :=
  (∀ z u, 0 ≤ W z u) ∧
  (∀ z z' u, |W z u - W z' u| ≤ M * ∑ i ∈ V, |z i - z' i|) ∧
  (∀ x : UProbe.Grid n q, avg B w (fun y => W (UProbe.priority x) (UProbe.priority y)) ≤ 1)

lemma wt_pos (B : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (z : UProbe.Grid n q) : 0 ≤ wt B w z := by
  unfold wt UProbe.ok UProbe.density
  split_ifs <;> positivity

lemma ind_range (F : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (z : UProbe.Grid n q) :
    0 ≤ ind F w z ∧ ind F w z ≤ 1 := by unfold ind; split <;> simp

omit [NeZero n] in
lemma prediction {r : ℤ} (hc : 0 < C) (hB : B.Nonempty) (hF : B.card ≤ C*(F ∩ B).card)
    (h : UProbe.law C K S B F r) :
    (99:ℝ)/(100*C) * (200*(C:ℝ)^3) ≤ r := by
  classical
  have total : (∑ x ∈ B, USlim.value C F x) = ((F ∩ B).card:ℤ) * (200*(C:ℤ)^3) := by
    have eq : B.filter (fun x => x ∈ F) = F ∩ B := by
      ext x
      simp [and_comm]
    unfold USlim.value USlim.scale
    rw [← sum_filter, eq, sum_const, nsmul_eq_mul]
  have hsum := h ∅ (by simp) (fun _ => 1) (fun _ _ _ => rfl) (fun _ => by norm_num)
  simp only [mul_one, sum_sub_distrib, total, sum_const, nsmul_eq_mul] at hsum
  have hcard : (B.card:ℤ) ≤ (C:ℤ)*(F ∩ B).card := by exact_mod_cast hF
  have hpos : (0:ℤ) < B.card := by exact_mod_cast card_pos.mpr hB
  have hpred : 200*(C:ℤ)^2 ≤ r + (C:ℤ) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ 200*(C:ℤ)^2 * ((C:ℤ)*(F ∩ B).card) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = ((F ∩ B).card:ℤ) * (200*(C:ℤ)^3) := by ring
      _ ≤ _ := by
        rw [add_mul, mul_comm r]
        exact sub_le_iff_le_add'.mp hsum
  have hc1 : (1:ℤ) ≤ C := by exact_mod_cast (show 1 ≤ C from hc)
  have hc2 : (C:ℤ) ≤ (C:ℤ)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hc1 (show 1 ≤ (2:ℕ) by decide)
  have hl : 198*(C:ℤ)^2 ≤ r := by linarith only [hpred, hc1, hc2]
  calc
    _ = 198*(C:ℝ)^2 := by
      have hp : (0:ℝ) < C := by exact_mod_cast hc
      field_simp <;> ring
    _ ≤ _ := by exact_mod_cast hl

omit [NeZero n] in
lemma dens_pos (hB : B.Nonempty) : 0 < UProbe.density B := by
  unfold UProbe.density
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr hB)) (Nat.cast_pos.mpr Fintype.card_pos)

omit [NeZero n] in
lemma avg_mass (hw : UProbe.Sorted w) (hB : B.Nonempty) : avg B w (fun _ => 1) ≤ 1 := by
  let g : UBound.Word n → ℝ := fun x => if x ∈ B then 1 else 0
  have hg : (𝔼 x, g x) = UProbe.density B := by
    unfold g UProbe.density
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter,
      show (univ.filter (fun x => x ∈ B)) = B by ext; simp,
      sum_const, nsmul_eq_mul, mul_one]
  calc
    _ = (𝔼 z, UProbe.ok z * g (w z)) / UProbe.density B := by
      unfold avg
      rw [expect_div]
      refine expect_congr rfl fun z _ => ?_
      by_cases hz : w z ∈ B <;> simp [wt, g, hz]
    _ = 𝔼 z : UProbe.Grid n q, UProbe.ok z := by
      rw [UProbe.grid_dist w hw g, hg]
      exact (div_eq_iff (dens_pos hB).ne').mpr rfl
    _ ≤ 1 := by
      refine expect_le univ_nonempty fun z _ => ?_
      unfold UProbe.ok
      split <;> norm_num

lemma flat_close (hw : UProbe.Sorted w) (hc : 0 < C) (hB : B.Nonempty)
    (hF : B.card ≤ C*(F ∩ B).card) (hh : USlim.Flat C K S B F) {l : ℕ} [NeZero l]
    (hs : (U \ S).card + l ≤ K) (hm : 0 ≤ M)
    (hd : (401:ℝ)*C^3 * M * U.card ≤ C * Real.sqrt l)
    (he : 401*(C:ℝ)^3 * M * (U.card*2) ≤ ((C:ℝ)*UProbe.density B) * Real.sqrt n) :
    close B F w U M (3/(200*(C:ℝ)^2)) (99/(100*(C:ℝ))) := by
  intro g hg hn
  obtain ⟨_, _, r, lawr, bound⟩ := ulam_flat_priority_grid (q := q) hc hB hh
  have reg : UProbe.regular U M (fun x => -g x) := by
    constructor
    · intro x
      simpa only [abs_neg] using hg.1 x
    · intro x y
      rw [show -g x - -g y = -(g x - g y) by ring, abs_neg]
      exact hg.2 x y
  have test := bound l U hs M hm hd he w hw (fun x => -g x) reg
  have dp := dens_pos hB
  let G := avg B w (fun z => g (UProbe.priority z))
  let J := avg B w (fun z => ind F w z * g (UProbe.priority z))
  have gp : 0 ≤ G := expect_nonneg fun z _ => mul_nonneg (wt_pos B w z) (hn _)
  have key : (r:ℝ)*G - 200*(C:ℝ)^3*J ≤ 3*(C:ℝ) := by
    apply le_of_mul_le_mul_right _ dp
    refine le_trans (le_of_eq ?_) test
    unfold G J avg
    rw [mul_expect, mul_expect, ← expect_sub_distrib, expect_mul]
    refine expect_congr rfl fun z _ => ?_
    by_cases hz : w z ∈ B
    · have ez : UProbe.ok z = wt B w z * UProbe.density B := by
        rw [wt, if_pos hz, div_mul_cancel₀ _ dp.ne']
      have ev : (USlim.value C F (w z) : ℝ) = 200*(C:ℝ)^3 * ind F w z := by
        by_cases h : w z ∈ F <;> simp [USlim.value, USlim.scale, ind, h]
      rw [if_pos hz, UProbe.resid, Int.cast_sub, ev, ez]
      ring
    · simp [wt, hz]
  have cp : 0 < (C:ℝ) := Nat.cast_pos.mpr hc
  have err : 200*(C:ℝ)^3 * (3/(200*(C:ℝ)^2)) = 3*(C:ℝ) := by
    field_simp <;> ring
  change 99/(100*(C:ℝ)) * G ≤ J + 3/(200*(C:ℝ)^2)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 200*(C:ℝ)^3 by positivity)
  calc
    _ = (99/(100*(C:ℝ)) * (200*(C:ℝ)^3)) * G := by ring
    _ ≤ (r:ℝ) * G := mul_le_mul_of_nonneg_right (prediction hc hB hF lawr) gp
    _ ≤ 200*(C:ℝ)^3*J + 3*(C:ℝ) := by linarith only [key]
    _ = _ := by rw [mul_add, err]

lemma taper (hw : UProbe.Sorted w) (hB : B.Nonempty) (hm : 0 ≤ M)
    {W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (h : tame B w U M W)
    (f : UProbe.Grid n q → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∃ g : (Fin n → ℝ) → ℝ, UProbe.regular U M g ∧ (∀ z, 0 ≤ g z) ∧
      ∀ x : UProbe.Grid n q, g (UProbe.priority x) = avg B w (fun y => W (UProbe.priority x) (UProbe.priority y) * f y) := by
  let G (z : Fin n → ℝ) := avg B w (fun y => W z (UProbe.priority y) * f y)
  have mass : (𝔼 y, wt B w y) ≤ 1 := by
    simpa only [avg, mul_one] using avg_mass hw hB
  have pos (z : Fin n → ℝ) : 0 ≤ min 1 (G z) :=
    le_min zero_le_one (expect_nonneg fun y _ =>
      mul_nonneg (wt_pos B w y) (mul_nonneg (h.1 z (UProbe.priority y)) (hf y).1))
  refine ⟨fun z => min 1 (G z), ⟨?_, ?_⟩, pos, ?_⟩
  · intro z
    rw [abs_of_nonneg (pos z)]
    exact min_le_left _ _
  · intro z z'
    let D := M * ∑ i ∈ U, |z i - z' i|
    have hd : 0 ≤ D := mul_nonneg hm (sum_nonneg fun _ _ => abs_nonneg _)
    refine (abs_min_sub_min_le_max 1 (G z) 1 (G z')).trans (max_le ?_ ?_)
    · simpa only [sub_self, abs_zero] using hd
    unfold G avg
    rw [← expect_sub_distrib]
    calc
      _ ≤ 𝔼 y, wt B w y * D := by
        refine (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_)
        rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (wt_pos B w y),
          abs_of_nonneg (hf y).1]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (abs_nonneg _) (hf y).2).trans (h.2.1 z z' (UProbe.priority y)))
          (wt_pos B w y)
      _ ≤ D := by
        rw [← expect_mul]
        exact mul_le_of_le_one_left hd mass
  · intro x
    refine min_eq_right (le_trans ?_ (h.2.2 x))
    exact expect_le_expect fun y _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (h.1 (UProbe.priority x) (UProbe.priority y)) (hf y).2) (wt_pos B w y)


lemma commute (B B' : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n) (g : UProbe.Grid n q → UProbe.Grid n q → ℝ) :
    avg B w (fun x => avg B' w (g x)) = avg B' w (fun y => avg B w (fun x => g x y)) := by
  unfold avg
  simp only [mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun y _ => expect_congr rfl fun x _ => mul_left_comm _ _ _

def integral (B B' : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (f g : UProbe.Grid n q → ℝ) : ℝ :=
  avg B w (fun x => avg B' w (fun y => f x * (W (UProbe.priority x) (UProbe.priority y) * g y)))

lemma exchange (B B' : UBound.Fam n) (w : UProbe.Grid n q → UBound.Word n)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (f g : UProbe.Grid n q → ℝ) :
    integral B B' w W f g = integral B' B w (fun y x => W x y) g f := by
  unfold integral
  rw [commute]
  unfold avg
  refine expect_congr rfl fun y _ => ?_
  refine congrArg (wt B' w y * ·) (expect_congr rfl fun x _ => ?_)
  ring

lemma cost {B' : UBound.Fam n} {err a : ℝ} (hw : UProbe.Sorted w) (hB : B'.Nonempty)
    (hm : 0 ≤ M) {W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (h : tame B' w U M W) (p : close B F w U M err a)
    (f : UProbe.Grid n q → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    a * integral B B' w W (fun _ => 1) f ≤ integral B B' w W (ind F w) f + err := by
  obtain ⟨g,hg,gn,ge⟩ := taper hw hB hm h f hf
  have x := p g hg gn
  have eq (v : UProbe.Grid n q → ℝ) :
      integral B B' w W v f = avg B w (fun x => v x * g (UProbe.priority x)) := by
    unfold integral avg
    refine expect_congr rfl fun x _ => ?_
    dsimp only
    rw [ge x]
    unfold avg
    simp only [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    ring
  simpa only [eq,one_mul] using x

lemma numeric {x y z c : ℝ} (hc : 1 ≤ c) (hx : 17/20 ≤ x)
    (hy : 99/(100*c)*x ≤ y + 3/(200*c^2)) (hz : 99/(100*c)*y ≤ z + 3/(200*c^2)) :
    3/4 ≤ c^2*z := by
  have cp : 0 < c := by linarith
  have y' : 4/5 ≤ c*y := by
    field_simp at hy
    nlinarith only [hy,hc,mul_le_mul_of_nonneg_left hx cp.le]
  field_simp at hz
  nlinarith only [hz,y']

end
end UBox
open UBound USlim Finset
open scoped BigOperators

theorem ulam_flat_product_means {n q C K l : ℕ} [NeZero n] [NeZero q] [NeZero l]
    {S U : UBound.Pool n} {B B' F G : UBound.Fam n} {w : UProbe.Grid n q → UBound.Word n}
    {M : ℝ} (hw : UProbe.Sorted w) (hc : 0 < C) (hB : B.Nonempty) (hB' : B'.Nonempty)
    (hF : B.card ≤ C*(F ∩ B).card) (hG : B'.card ≤ C*(G ∩ B').card)
    (hf : USlim.Flat C K S B F) (hg : USlim.Flat C K S B' G)
    (hs : (U \ S).card + l ≤ K) (hm : 0 ≤ M)
    (hd : (401:ℝ)*C^3 * M * U.card ≤ C * Real.sqrt l)
    (he : 401*(C:ℝ)^3 * M * (U.card*2) ≤ ((C:ℝ)*UProbe.density B) * Real.sqrt n)
    (he' : 401*(C:ℝ)^3 * M * (U.card*2) ≤ ((C:ℝ)*UProbe.density B') * Real.sqrt n)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (h : UBox.tame B' w U M W) (h' : UBox.tame B w U M (fun y x => W x y))
    (hx : 17/20 ≤ UBox.integral B B' w W (fun _ => 1) (fun _ => 1)) :
    3/4 ≤ (C:ℝ)^2 * UBox.integral B B' w W (UBox.ind F w) (UBox.ind G w) := by
  have left := UBox.flat_close hw hc hB hF hf hs hm hd he
  have right := UBox.flat_close hw hc hB' hG hg hs hm hd he'
  have hy := UBox.cost hw hB' hm h left (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hz := UBox.cost hw hB hm h' right (UBox.ind F w) (UBox.ind_range _ _)
  rw [UBox.exchange B' B, UBox.exchange B' B] at hz
  exact UBox.numeric (by exact_mod_cast (show 1 ≤ C from hc)) hx hy hz
