import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsRepeatedBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsBudgetClassLaw
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_linear_bid_packing

Topic: fair_division   Node: 572863430f04

Provenance: original. Related work: OP-4106, IN-2760. For the cost bound see Lemma 2 of Constant-Factor MMS Allocations Exist for Subadditive Valuations (https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf). Compare its §5 for retry lists with a protection bid. arXiv:2611.05073, Theorem 1.4, repeats class draws a fixed number of times. Here alternative draws at spent positions bound the probability of many adaptive replacements. See state/campaigns/subadditive_half_mms/retry.md.

Let m, n, d be natural numbers with n positive and 42*n < d. For each of n agents i take a monotone predicate W i on finite subsets of Fin m. Suppose each agent has d pairwise disjoint classes of goods in Fin m and that for every one of their classes C and every set S of goods, the part of C inside S or the part of C outside S satisfies that agent’s predicate. There exist pairwise disjoint sets of goods, one for each agent, each satisfying the predicate of its agent.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
namespace MmsLinearBids
open Finset MmsBids MmsRepeat
open scoped Classical
noncomputable section
variable {α X : Type} [Fintype α] [DecidableEq α] [Fintype X] {d n L : ℕ}

omit [DecidableEq α] [Fintype X] in
lemma envelope (b : Fin n → X → α → Fin (L+2)) (K : ℕ) (hL : 28*n*K ≤ L)
    (hb : ∀ j a, cost (b j a) ≤ K) (U : Fin n → Finset X)
    (hu : ∑ j, (U j).card ≤ 28*n) :
    ∃ y : α → Fin (L+1), cost y ≤ L ∧ ∀ j, ∀ a ∈ U j, ∀ e, (b j a e : ℕ) ≤ y e := by
  let u (e : α) := ∑ j, ∑ a ∈ U j, (b j a e : ℕ)
  have total : (∑ e, (u e : ℝ)) ≤ L := by
    simp only [u, Nat.cast_sum]
    rw [sum_comm]
    have key (j) : ∑ e, ∑ a ∈ U j, ((b j a e : ℕ):ℝ) ≤ (U j).card * (K:ℝ) := by
      rw [sum_comm]
      simpa [cost] using sum_le_sum (s:=U j) (fun a _ => hb j a)
    refine le_trans (sum_le_sum fun j _ => key j) ?_
    rw [← sum_mul]
    exact_mod_cast (Nat.mul_le_mul_right K hu).trans hL
  have bound (e : α) : u e ≤ L := by
    have t := single_le_sum (f:=fun x => (u x : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ e)
    exact_mod_cast t.trans total
  refine ⟨fun e => ⟨u e,Nat.lt_succ_iff.mpr (bound e)⟩, total,fun j a ha e => ?_⟩
  change (b j a e : ℕ) ≤ u e
  exact (single_le_sum (f:=fun a => (b j a e : ℕ)) (fun _ _ => Nat.zero_le _) ha).trans
    (single_le_sum (f:=fun j => ∑ a ∈ U j, (b j a e : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ j))

lemma pack (hn : 0 < n) (K : ℕ) (hL : 28*n*K ≤ L)
    {W : Fin n → Finset α → Prop} (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (b : Fin n → X → α → Fin (L+2)) (p : Fin n → X → ℝ)
    (p0 : ∀ i a, 0 ≤ p i a) (pn : ∀ i, ∑ a, p i a = 1)
    (hb : ∀ j a, cost (b j a) ≤ K)
    (hm : ∀ i y, ∑ a, p i a * miss (W i) (b i a) y ≤ 2/3) :
    ∃ S : Fin n → Finset α, (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  let Xb (x : Fin n → X) (i : Fin n) := b i (x i)
  let B (i : Fin n) (x : Fin n → X) := ¬W i (share (Xb x) i)
  have aux (i : Fin n) (U : Fin n → Finset X) (hu : ∑ j, (U j).card ≤ 28*n) :
      ∃ D : X → Prop, (∑ a, p i a * ind (D a) ≤ 2/3) ∧
        ∀ x, B i x → (∀ j, j ≠ i → x j ∈ U j) → D (x i) := by
    obtain ⟨y,hy,hw⟩ := envelope b K hL hb U hu
    refine ⟨fun a => ¬W i (univ.filter fun e => (cap y e : ℕ) < b i a e),hm i y,
      fun x hx hu hx' => hx (mono _ _ _ ?_ hx')⟩
    intro e he
    obtain ⟨a,he⟩ := mem_filter.mp he
    rw [show cap y = y from if_pos hy] at he
    exact mem_filter.mpr ⟨a,fun j ne => Fin.lt_def.mpr ((hw j _ (hu j ne) e).trans_lt he)⟩
  obtain ⟨x,hx⟩ := mms_box_escape hn p p0 pn B aux
  refine ⟨share (Xb x),fun i => Classical.byContradiction (hx i), fun i j ne =>
    disjoint_left.mpr fun e a c => ?_⟩
  exact absurd ((mem_filter.mp a).2 j ne.symm) (not_lt.mpr ((mem_filter.mp c).2 i ne).le)
end
end MmsLinearBids

set_option maxHeartbeats 1200000
namespace MmsBudgetPlay
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {d n L : ℕ}

lemma price_sum {C : Fin d → Finset α} (h : Pairwise fun i j => Disjoint (C i) (C j))
    (y : α → Fin (L+1)) : ∑ i, (price (C i) y : ℝ) ≤ cost y := by
  have t := Finset.sum_biUnion (s:=univ) (t:=C) (f:=fun e => (y e : ℕ))
    (fun i _ j _ ne => h ne)
  unfold price cost
  push_cast
  have u : ∑ i, ∑ e ∈ C i, (y e : ℕ) ≤ ∑ e, (y e : ℕ) := by
    rw [← t]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => Nat.zero_le _)
  exact_mod_cast u

lemma law (L b : ℕ) (d0 : 0 < d) (W : Finset α → Prop) (C : Fin d → Finset α)
    (mono : ∀ S T, S ⊆ T → W S → W T) (hc : Pairwise fun i j => Disjoint (C i) (C j))
    (cut : ∀ i S, W (C i ∩ S) ∨ W (C i \ S)) :
    ∃ q : (α → Fin (L+2)) → ℝ, (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 ∧
      (∀ x, q x ≠ 0 → cost x ≤ b + (Fintype.card α:ℝ)) ∧
      ∀ y : α → Fin (L+1), (d:ℝ)*b * ∑ x, q x * ind (¬W (univ.filter fun e => (y e:ℕ) < x e)) ≤ cost y := by
  choose p p0 p1 pc pm using fun i => mms_budget_class_law L b W (C i) mono (cut i)
  have dp : (0:ℝ) < d := by exact_mod_cast d0
  refine ⟨fun x => (∑ i, p i x) / d,fun x => div_nonneg (sum_nonneg fun _ _ => p0 _ _) dp.le,?_,?_,?_⟩
  · rw [← sum_div,sum_comm]
    simp [p1,dp.ne']
  · intro x hx
    by_contra! h
    apply hx
    change (∑ i, p i x) / d = 0
    rw [sum_eq_zero fun i _ => by_contra fun hh => (not_le.mpr h) (pc i x hh),zero_div]
  · intro y
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    have hh := (sum_le_sum fun i _ => pm i y).trans (price_sum hc y)
    rw [← mul_sum] at hh
    apply le_trans (le_of_eq ?_) hh
    field_simp

end
end MmsBudgetPlay

theorem mms_linear_bid_packing {m n d : ℕ} (hn : 0 < n) (hd : 42*n < d)
    {W : Fin n → Finset (Fin m) → Prop} {C : Fin n → Fin d → Finset (Fin m)}
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) (h : mms_cut_blocks W C) :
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
    MmsBudgetPlay.law L b d0 (W i) (C i) (mono i) (h i).1 (h i).2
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
