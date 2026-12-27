import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCover

/-!
# cake_interval_cover_sound

Topic: fair_division   Node: f4185b8a7486

Provenance: helper lemma. Helper for cake_protocol_of_common_certificate, OP-4381. Applies the signed integer interval cover to compatible real cell values.

An interval cover bounds the unnormalized demand evaluated on any nonnegative real vector x with the same total as w and the same sum as w on each query interval in row i before r.
-/

noncomputable section
namespace CakeRun
open Finset MeasureTheory

variable {n m t : ℕ}

def part (x : Fin m → ℝ) (a b : ℕ) : ℝ :=
  ∑ l : Fin m, if a ≤ l.val ∧ l.val < b then x l else 0

def total (x : Fin m → ℝ) (b : ℕ) : ℝ :=
  ∑ l : Fin m, if l.val < b then x l else 0

lemma total_zero (x : Fin m → ℝ) : total x 0 = 0 := by simp [total]

lemma total_end (x : Fin m → ℝ) : total x m = ∑ l, x l := by
  unfold total
  exact sum_congr rfl (fun l _ => if_pos l.isLt)

lemma total_mono {x : Fin m → ℝ} (hx : ∀ l, 0 ≤ x l) : Monotone (total x) := by
  intro a b ab
  refine sum_le_sum fun l _ => ?_
  split
  · rename_i hl
    rw [if_pos (hl.trans_le ab)]
  · split
    · exact hx l
    exact le_rfl

lemma part_diff (x : Fin m → ℝ) {a b : ℕ} (ab : a ≤ b) :
    part x a b = total x b - total x a := by
  unfold part total
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases la : l.val < a
  · simp [la,la.trans_le ab,not_le.mpr la]
  simp [la,le_of_not_gt la]

lemma cover_pay {who : Fin t → Fin n} {lo hi : Fin t → ℕ} {w : Fin m → ℕ}
    {i : Fin n} {r : ℕ} {d : Fin m → ℤ} {u : ℝ}
    (h : cake_interval_cover who lo hi w i r d u)
    (x : Fin m → ℝ) (nn : ∀ l, 0 ≤ x l) (all : ∑ l, x l = ∑ l, (w l : ℝ))
    (agree : ∀ a : Fin t, a.val < r → who a = i →
      part x (lo a) (hi a) = part (fun l => (w l : ℝ)) (lo a) (hi a)) :
    ∑ l, x l * (d l : ℝ) ≤ u := by
  obtain ⟨z,c,_,_,dom,cost⟩ := h
  let f (l : Fin m) : ℤ := z + ∑ a : Fin t,
    if a.val < r ∧ who a = i ∧ lo a ≤ l.val ∧ l.val < hi a then c a else 0
  let F (y : Fin m → ℝ) := ∑ l, y l * (f l : ℝ)
  have formula (y : Fin m → ℝ) :
      F y = (∑ l, y l) * (z : ℝ) + ∑ a : Fin t,
        if a.val < r ∧ who a = i then part y (lo a) (hi a) * (c a : ℝ) else 0 := by
    unfold F f
    push_cast
    simp only [mul_add, sum_add_distrib, mul_sum]
    rw [sum_mul,sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < r ∧ who a = i
    · rw [if_pos ha,part,sum_mul]
      apply sum_congr rfl
      intro l _
      simp only [ha.1,ha.2,true_and]
      split <;> simp
    rw [if_neg ha]
    apply sum_eq_zero
    intro l _
    have hbad : ¬ (a.val < r ∧ who a = i ∧ lo a ≤ l.val ∧ l.val < hi a) :=
      fun h => ha ⟨h.1,h.2.1⟩
    simp [hbad]
  have eq : F x = F (fun l => (w l : ℝ)) := by
    rw [formula,formula,all]
    congr 1
    apply sum_congr rfl
    intro a _
    split
    · rename_i h
      rw [agree a h.1 h.2]
    rfl
  refine le_trans (b:=F x) ?_ ?_
  · refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (nn _)
    exact_mod_cast (show d l ≤ f l from dom l)
  rw [eq]
  change ((∑ l, (w l : ℤ) * f l : ℤ) : ℝ) ≤ u at cost
  rw [Int.cast_sum] at cost
  simpa only [Int.cast_mul,Int.cast_natCast,F] using cost

end CakeRun
end

theorem cake_interval_cover_sound {n m t : ℕ} {who : Fin t → Fin n} {lo hi : Fin t → ℕ}
    {w : Fin m → ℕ} {i : Fin n} {r : ℕ} {d : Fin m → ℤ} {u : ℝ}
    (h : cake_interval_cover who lo hi w i r d u)
    (x : Fin m → ℝ) (nn : ∀ l, 0 ≤ x l) (all : ∑ l, x l = ∑ l, (w l : ℝ))
    (agree : ∀ a : Fin t, a.val < r → who a = i →
      (∑ l : Fin m, if lo a ≤ l.val ∧ l.val < hi a then x l else 0) =
        ∑ l : Fin m, if lo a ≤ l.val ∧ l.val < hi a then (w l : ℝ) else 0) :
    ∑ l, x l * (d l : ℝ) ≤ u := by
  exact CakeRun.cover_pay h x nn all agree
