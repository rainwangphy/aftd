import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamOrderedGapSupport

/-!
# ulam_anchor_margin_correction

Topic: combinatorics   Node: 79d7e2a31bc9

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and cells-3959.md.

Suppose d≥2 and the anchors are partitioned into d opposite orders. Given rational changes F,G of the gap lengths with equal total and bounded in absolute value by E, a signed change on UGapBlock.support realizes both lists exactly, with every change bounded by (1+2n(n+1))E.
-/

set_option maxHeartbeats 1200000
namespace UFlow
open UBound UGap Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {a b : Word n} {r : Fin n → ℕ}


def jump (k : Fin n) (j : Gap n) (c : Fin d) (x y : Gap n) (t : Fin d) : ℚ :=
  if y = j ∧ t = c then
    (if x = k.succ then 1 else 0) - (if x = k.castSucc then 1 else 0)
  else 0

lemma jumpRow (k : Fin n) (j : Gap n) (c : Fin d) (x : Gap n) :
    (∑ y, ∑ t, jump k j c x y t) =
      (if x = k.succ then 1 else 0) - (if x = k.castSucc then 1 else 0) := by
  rw [Finset.sum_eq_single j]
  · simp [jump]
  · intro y _ hy
    simp [jump, hy]
  · simp

lemma jumpCol (k : Fin n) (j : Gap n) (c : Fin d) (y : Gap n) :
    (∑ x, ∑ t, jump k j c x y t) = 0 := by
  by_cases hy : y = j
  · simp [jump, hy, Finset.sum_sub_distrib]
  · simp [jump, hy]

lemma jumpCost (k : Fin n) (j : Gap n) (c : Fin d) (x y : Gap n) (t : Fin d) :
    |jump k j c x y t| ≤ 1 := by
  unfold jump
  split_ifs <;> norm_num

lemma jumpOff {k : Fin n} {j : Gap n} {c : Fin d}
    (h : UGapBlock.support a b r d k.castSucc j c.val)
    (g : UGapBlock.support a b r d k.succ j c.val)
    {x y : Gap n} {t : Fin d} (e : ¬ UGapBlock.support a b r d x y t.val) :
    jump k j c x y t = 0 := by
  unfold jump
  split
  · rename_i ht
    obtain ⟨rfl, rfl⟩ := ht
    have hs : x ≠ k.succ := fun hx => e (hx.symm ▸ g)
    have hc : x ≠ k.castSucc := fun hx => e (hx.symm ▸ h)
    rw [if_neg hs, if_neg hc, sub_self]
  · rfl


lemma paths (hd : 2 ≤ d) (hr : Ranked a b d r) (i : Gap n) :
    ∃ V : Gap n → Gap n → Fin d → ℚ,
      (∀ x, (∑ y, ∑ t, V x y t) = (if x = i then 1 else 0) - (if x = 0 then 1 else 0)) ∧
      (∀ y, (∑ x, ∑ t, V x y t) = 0) ∧
      (∀ x y t, |V x y t| ≤ (i.val:ℚ)) ∧
      ∀ x y t, ¬UGapBlock.support a b r d x y t.val → V x y t = 0 := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨fun _ _ _ => 0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨j,m,h,h'⟩ := UGapBlock.connected hd hr k
    let c : Fin d := ⟨m,h.1⟩
    obtain ⟨V,row,col,cost,off⟩ := ih
    refine ⟨fun x y t => V x y t + jump k j c x y t, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [sum_add_distrib,row,jumpRow]
      ring
    · intro y
      simp only [sum_add_distrib,col,jumpCol,add_zero]
    · intro x y t
      refine (abs_add_le _ _).trans ?_
      simpa only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] using
        add_le_add (cost x y t) (jumpCost k j c x y t)
    intro x y t e
    simp only [off x y t e, jumpOff (c := c) h h' e, add_zero]

lemma matchedFlow (hd : 2 ≤ d) (hr : Ranked a b d r) (G : Gap n → ℚ) {E : ℚ}
    (bound : ∀ y, |G y| ≤ E) :
    ∃ (p : Equiv.Perm (Gap n)) (V : Gap n → Gap n → Fin d → ℚ),
      (∀ x, ∑ y, ∑ t, V x y t = G (p x)) ∧
      (∀ y, ∑ x, ∑ t, V x y t = G y) ∧
      (∀ x y t, |V x y t| ≤ E) ∧
      ∀ x y t, ¬ UGapBlock.support a b r d x y t.val → V x y t = 0 := by
  obtain ⟨p, hp⟩ := UGapBlock.matched hd hr
  choose c hc using hp
  let k : Gap n → Fin d := fun x => ⟨c x, (hc x).1⟩
  let V : Gap n → Gap n → Fin d → ℚ := fun x y t =>
    if t = k x then (if y = p x then G y else 0) else 0
  have hV (x y : Gap n) : (∑ t, V x y t) = if y = p x then G y else 0 := by
    simp [V]
  refine ⟨p, V, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [hV]
  · intro y
    obtain ⟨z, rfl⟩ := p.surjective y
    simp [hV, p.injective.eq_iff]
  · intro x y t
    have hE : |(0 : ℚ)| ≤ E := by
      rw [abs_zero]
      exact (abs_nonneg _).trans (bound y)
    unfold V
    split_ifs <;> first | exact bound y | exact hE
  · intro x y t hn
    by_cases ht : t = k x
    · by_cases hy : y = p x
      · subst y
        subst t
        exact (hn (hc x)).elim
      · simp [V, hy]
    · simp [V, ht]


lemma mix (V : Gap n → Gap n → Gap n → Fin d → ℚ)
    (row : ∀ i x, (∑ y, ∑ t, V i x y t) =
      (if x = i then 1 else 0) - (if x = 0 then 1 else 0))
    (col : ∀ i y, (∑ x, ∑ t, V i x y t) = 0)
    (cost : ∀ i x y t, |V i x y t| ≤ (n : ℚ))
    (z : Gap n → ℚ) (zero : ∑ i, z i = 0)
    {E : ℚ} (bound : ∀ i, |z i| ≤ E) :
    let W := fun x y t => ∑ i, z i * V i x y t
    (∀ x, (∑ y, ∑ t, W x y t) = z x) ∧
    (∀ y, (∑ x, ∑ t, W x y t) = 0) ∧
    ∀ x y t, |W x y t| ≤ ((n : ℚ) + 1) * E * n := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · intro x
    calc
      (∑ y, ∑ t, W x y t) = ∑ y, ∑ i, ∑ t, z i * V i x y t :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i, z i * (∑ y, ∑ t, V i x y t) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = z x := by
        simp only [row, mul_sub, sum_sub_distrib]
        rw [← sum_mul, zero, zero_mul, sub_zero]
        simp [mul_ite]
  · intro y
    calc
      (∑ x, ∑ t, W x y t) = ∑ x, ∑ i, ∑ t, z i * V i x y t :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i, z i * (∑ x, ∑ t, V i x y t) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = 0 := by simp [col]
  · intro x y t
    calc
      |W x y t| ≤ ∑ i, |z i * V i x y t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Gap n, E * (n : ℚ) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (bound i) (cost i x y t) (abs_nonneg _)
          ((abs_nonneg _).trans (bound i))
      _ = ((n : ℚ) + 1) * E * n := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp [Gap, mul_assoc]


end
end UFlow
open Finset

theorem ulam_anchor_margin_correction {n d : ℕ} (hd : 2 ≤ d)
    {a b : UBound.Word n} {r : Fin n → ℕ} (hr : UGap.Ranked a b d r)
    (F G : UGap.Gap n → ℚ) (total : ∑ i, F i = ∑ j, G j)
    {E : ℚ} (lf : ∀ i, |F i| ≤ E) (rg : ∀ j, |G j| ≤ E) :
    ∃ W : UGap.Gap n → UGap.Gap n → Fin d → ℚ,
      (∀ i, ∑ j, ∑ c, W i j c = F i) ∧
      (∀ j, ∑ i, ∑ c, W i j c = G j) ∧
      (∀ i j c, |W i j c| ≤ (1 + 2*(n+1:ℚ)*n) * E) ∧
      ∀ i j c, ¬UGapBlock.support a b r d i j c.val → W i j c = 0 := by
  obtain ⟨p,A,ar,ac,ab,ao⟩ := UFlow.matchedFlow hd hr G rg
  choose V row col cost off using UFlow.paths hd hr
  let z (i) := F i - G (p i)
  have zero : ∑ i, z i = 0 := by
    simp only [z,sum_sub_distrib,total,Equiv.sum_comp p G, sub_self]
  have bound (i) : |z i| ≤ 2*E := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (lf i) (rg (p i)))
  have le (i x y t) : |V i x y t| ≤ (n:ℚ) := by
    refine (cost i x y t).trans ?_
    have h : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    exact_mod_cast h
  obtain ⟨br,bc,bb⟩ := UFlow.mix V row col le z zero bound
  refine ⟨fun x y t => A x y t + ∑ i, z i * V i x y t,?_,?_,?_,?_⟩
  · intro x
    simp only [sum_add_distrib,ar,br]
    unfold z
    ring
  · intro y
    simp only [sum_add_distrib,ac,bc,add_zero]
  · intro x y t
    refine (abs_add_le _ _).trans ((add_le_add (ab x y t) (bb x y t)).trans ?_)
    exact le_of_eq (by ring)
  intro x y t e
  simp only [ao x y t e, zero_add]
  exact sum_eq_zero fun i _ => by rw [off i x y t e,mul_zero]
