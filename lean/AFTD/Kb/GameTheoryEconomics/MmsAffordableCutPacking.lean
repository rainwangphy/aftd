import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsLinearBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsBudgetClassLaw
import AFTD.Kb.GameTheoryEconomics.MmsRepeatedBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_affordable_cut_packing

Topic: fair_division   Node: 9d5959da3361

Provenance: helper lemma. OP-4106, IN-2760. See state/campaigns/subadditive_half_mms/retry.md. Adapt the one-class guarantee of Lemma 2, https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf, with two possible draws on each spent bid in place of fixed-length trials.

Let n be positive and d > 42 n. Each of n players has a monotone winning predicate on subsets of the m goods. For every nonnegative price vector, each player has some set costing at most 1/d of the total price on which at least one side of every cut wins for that player. Then the players have pairwise disjoint winning sets.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 2000
namespace MmsAffordable
open Finset MmsBids MmsBudgetPlay
open scoped Classical
noncomputable section
variable {m d : ℕ}

lemma distribution (L b : ℕ) (W : Finset (Fin m) → Prop)
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (cheap : ∀ p : Fin m → ℝ, (∀ e, 0 ≤ p e) → ∃ C : Finset (Fin m),
      (d:ℝ) * (∑ e ∈ C, p e) ≤ ∑ e, p e ∧ ∀ S, W (C ∩ S) ∨ W (C \ S)) :
    ∃ p : (Fin m → Fin (L+2)) → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      (∀ x, p x ≠ 0 → cost x ≤ (b:ℝ) + m) ∧
      ∀ y : Fin m → Fin (L+1),
        (d:ℝ)*b * ∑ x, p x * ind (¬W (univ.filter fun e => (y e:ℕ) < x e)) ≤ cost y := by
  let I := {C : Finset (Fin m) // ∀ S, W (C ∩ S) ∨ W (C \ S)}
  let Y := Fin m → Fin (L+1)
  obtain ⟨C,_,cut⟩ := cheap 0 (fun _ => le_rfl)
  have : Nonempty I := ⟨⟨C,cut⟩⟩
  let A (c : I) (y : Y) := cost y - (d:ℝ)*price c.val y
  obtain ⟨p,q,v,p0,p1,q0,_,hp,hq⟩ := Minimax.minimax A
  let w (e : Fin m) := ∑ y : Y, q y * ((y e:ℕ):ℝ)
  obtain ⟨B,hc,cb⟩ := cheap w fun e => sum_nonneg fun y _ =>
    mul_nonneg (q0 y) (Nat.cast_nonneg _)
  have hcost : ∑ y, (price B y:ℝ) * q y = ∑ a ∈ B, w a := by
    simp only [price,Nat.cast_sum,sum_mul,w]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  have hfull : ∑ y, cost y * q y = ∑ a, w a := by
    simp only [cost,sum_mul,w]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  have v0 : 0 ≤ v := by
    refine le_trans ?_ (hq ⟨B,cb⟩)
    simp only [A,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    rw [← hcost,← hfull] at hc
    exact sub_nonneg.mpr hc
  choose r r0 r1 rc rm using fun c : I => mms_budget_class_law L b W c.val mono c.property
  refine ⟨fun x => ∑ c, p c * r c x,fun x => sum_nonneg fun c _ =>
    mul_nonneg (p0 c) (r0 c x),?_,?_,?_⟩
  · rw [sum_comm]
    simp only [← mul_sum,r1,mul_one,p1]
  · intro x hx
    by_contra! h
    apply hx
    refine sum_eq_zero fun c _ => ?_
    have he : r c x = 0 := by
      by_contra he
      exact (not_le.mpr h) (by simpa using rc c x he)
    exact mul_eq_zero_of_right _ he
  · intro y
    have t := v0.trans (hp y)
    simp only [A,mul_sub,sum_sub_distrib,← sum_mul,p1,one_mul] at t
    refine le_trans ?_ (sub_nonneg.mp t)
    simp only [sum_mul,mul_assoc]
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_sum, mul_left_comm (b:ℝ), mul_left_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rm c y) (Nat.cast_nonneg d)) (p0 c)

end
end MmsAffordable

open Finset in
theorem mms_affordable_cut_packing {m n d : ℕ} (hn : 0 < n) (hd : 42*n < d)
    {W : Fin n → Finset (Fin m) → Prop} (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (cheap : ∀ i, ∀ p : Fin m → ℝ, (∀ e, 0 ≤ p e) → ∃ C : Finset (Fin m),
      (d:ℝ) * (∑ e ∈ C, p e) ≤ ∑ e, p e ∧ ∀ S, W i (C ∩ S) ∨ W i (C \ S)) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  classical
  let b := 42*n*m+1
  let K := b+m
  let L := 28*n*K
  have d0 : 0 < d := by omega
  have dp : (0:ℝ) < d := by exact_mod_cast d0
  have bp : (0:ℝ) < b := by unfold b; positivity
  have hL : (L:ℝ) ≤ d * (b:ℝ) * (2/3:ℝ) := by
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
    have t := Nat.mul_le_mul_right b (show 42*n+1 ≤ d from hd)
    unfold L K b
    unfold b at t
    exact_mod_cast (show 28*n*(42*n*m+1+m)*3 ≤ d*(42*n*m+1)*2 by nlinarith)
  choose p p0 p1 pc pm using fun i =>
    MmsAffordable.distribution L b (W i) (mono i) (cheap i)
  let f (i : Fin n) (a : Fin m → Fin (L+2)) := if p i a = 0 then (0 : Fin m → Fin (L+2)) else a
  refine MmsLinearBids.pack hn K (le_refl L) mono f p p0 p1 ?_ ?_
  · intro i a
    unfold f
    split
    · simp [MmsBids.cost]
    · rename_i e; simpa [K] using pc i a e
  intro i y
  apply le_of_mul_le_mul_left _ (mul_pos dp bp)
  refine le_trans ?_ (le_trans (pm i (MmsRepeat.cap y)) ((MmsRepeat.cap_le y).trans hL))
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : p i a = 0
  · simp [he]
  · simp only [f, he, if_false, MmsRepeat.miss]
