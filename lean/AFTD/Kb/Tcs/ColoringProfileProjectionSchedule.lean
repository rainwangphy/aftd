import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionPaired
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionVirtual

/-!
# coloring_profile_projection_schedule

Topic: information   Node: 1c8c60a3b4be

Provenance: original. Related work: OP-4256, IN-3388. Toward coloring_profile_nested_shared_optimum using the deletion method of OP-3937. Related work in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. The latter theorem applies for a large number of rows compared to their maximum size. Rechecked on 2026-12-29. The path is a sequence of tight single and paired grid comparisons at prescribed loads. This extends the four-channel contact comparison to any number of successive adjacent pairs. Exact examples in 92369.

Let t be a natural number, s,k functions from Fin t to the natural numbers, z a positive real number and h in Fin t. Suppose 2≤s i and (s i)z<1 at every index i. Assume ColoringAnchor.valid s k h and ColoringSchedule.Path s k z (Finset.univ.erase h) (1−(s h)z). Then (i) there exist a natural n and an injective family A indexed by Fin t of subsets of Fin n with respective cardinalities s i and union all of Fin n, with ColoringAnchor.nested A and IsGraphIndepRadius at z for coloring_profile_covered_graph of the image of all indices under A. (ii) For every natural n and every family D indexed by Fin t of subsets of Fin n of the same respective sizes, any r satisfying IsGraphIndepRadius for coloring_profile_covered_graph of the image of all indices under D satisfies z≤r. The second family need not be injective or cover all letters.
-/

namespace ColoringSchedule
open Finset ColoringProjection ColoringHigh

inductive Path {t : ℕ} (s k : Fin t → ℕ) (z : ℝ) : Finset (Fin t) → ℝ → Prop
  | start : Path s k z ∅ 0
  | single {I : Finset (Fin t)} {i : Fin t} {E L : ℝ}
      (old : Path s k z I E) (fresh : i ∉ I) (order : ∀ a ∈ I, k a ≤ k i)
      (unit : Allows z E L (s i))
      (touch : E+(k i:ℝ)*z = (1-(s i:ℝ)*z+(k i:ℝ)*z)*(L+(k i:ℝ)*z)) :
      Path s k z (insert i I) L
  | pair {I : Finset (Fin t)} {i j : Fin t} {E L : ℝ}
      (old : Path s k z I E) (fresh : i ∉ I) (other : j ∉ insert i I)
      (order : ∀ a ∈ I, k a ≤ k i) (ij : k i ≤ k j)
      (sz : 2*z ≤ (s i:ℝ)*z) (st : (s i:ℝ)*z ≤ (s j:ℝ)*z)
      (tu : (s j:ℝ)*z+L ≤ 1) (lp : 0 < L)
      (pos : z ≤ (k i:ℝ)*z)
      (test : tests z E ((s i:ℝ)*z) ((s j:ℝ)*z) (1-L))
      (touch : E = chain ((s i:ℝ)*z) ((s j:ℝ)*z) (1-L) ((k i:ℝ)*z) ((k j:ℝ)*z)) :
      Path s k z (insert j (insert i I)) L

end ColoringSchedule

namespace ColoringSchedule
open Finset ColoringProjection ColoringHigh ColoringAnchor
noncomputable section
variable {t : ℕ} {s k : Fin t → ℕ} {z E L : ℝ} {h i : Fin t} {I : Finset (Fin t)}

def factor (s k : Fin t → ℕ) (z : ℝ) (i : Fin t) :=
  1-((s i-k i : ℕ):ℝ)*z

def matched (s k : Fin t → ℕ) (h : Fin t) (z : ℝ) (I : Finset (Fin t)) (E : ℝ) : Prop :=
  z * (∑ j : Fin (s h), ∏ a ∈ I, if j.val < k a then 1 else factor s k z a) =
    (∏ a ∈ I, factor s k z a) * ((s h:ℝ)*z + E)

lemma tail_sum {m n : ℕ} (le : m ≤ n) (C : ℝ) :
    (∑ j : Fin n, if j.val < m then (0:ℝ) else C) = ((n:ℝ)-m)*C := by
  let f := fun j : ℕ => if j < m then (0:ℝ) else C
  change (∑ j : Fin n, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  have a : (∑ j ∈ range m, f j) = 0 := by
    exact sum_eq_zero fun j hj => if_pos (mem_range.mp hj)
  have b : (∑ j ∈ range (n-m), f (m+j)) = ∑ _j ∈ range (n-m), C := by
    refine sum_congr rfl fun j _ => ?_
    exact if_neg (not_lt.mpr (Nat.le_add_right m j))
  have c := sum_range_add f m (n-m)
  rw [Nat.add_sub_of_le le,a,b] at c
  rw [c,zero_add,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub le]

lemma matched.add (old : matched s k h z I E) (v : valid s k h)
    (fresh : i ∉ I) (order : ∀ a ∈ I, k a ≤ k i)
    (touch : E+(k i:ℝ)*z = (1-(s i:ℝ)*z+(k i:ℝ)*z)*(L+(k i:ℝ)*z)) :
    matched s k h z (insert i I) L := by
  let d := factor s k z
  let f (j : Fin (s h)) (a : Fin t) := if j.val < k a then (1:ℝ) else d a
  let P := ∏ a ∈ I, d a
  have a (j : Fin (s h)) : (∏ a ∈ insert i I, f j a) =
      (∏ a ∈ I, f j a) + (if j.val < k i then 0 else P*(d i-1)) := by
    rw [prod_insert fresh]
    by_cases b : j.val < k i
    · rw [if_pos b,show f j i=1 from if_pos b,one_mul,add_zero]
    have c : (∏ a ∈ I, f j a) = P := by
      refine prod_congr rfl fun a ha => ?_
      exact if_neg (not_lt_of_ge ((order a ha).trans (le_of_not_gt b)))
    rw [if_neg b,c,show f j i=d i from if_neg b]
    ring
  change z * (∑ j : Fin (s h), ∏ a ∈ I, f j a) = P*((s h:ℝ)*z+E) at old
  change z * (∑ j : Fin (s h), ∏ a ∈ insert i I, f j a) =
    (∏ a ∈ insert i I, d a) * ((s h:ℝ)*z+L)
  simp_rw [a]
  rw [sum_add_distrib,tail_sum (v.2.1 i),prod_insert fresh]
  have eq : d i = 1-(s i:ℝ)*z+(k i:ℝ)*z := by
    unfold d factor
    rw [Nat.cast_sub (v.2.2 i)]
    ring
  change _ = d i * P * _
  rw [eq]
  linarith only [old,congrArg (fun x => P*x) touch]

lemma Path.balance (path : Path s k z I E) (v : valid s k h) :
    matched s k h z I E := by
  induction path with
  | start => simp [matched,mul_comm]
  | single _ fresh order _ touch ih => exact ih.add v fresh order touch
  | @pair I i j E L _ fresh other order ij _ _ _ _ _ _ touch ih =>
    let B := (1-(s j:ℝ)*z+(k j:ℝ)*z)*(L+(k j:ℝ)*z)-(k j:ℝ)*z
    have tr : E+(k i:ℝ)*z = (1-(s i:ℝ)*z+(k i:ℝ)*z)*(B+(k i:ℝ)*z) := by
      unfold B
      unfold chain at touch
      linarith only [touch]
    refine (ih.add v fresh order tr).add v other ?_ ?_
    · intro a ha
      rcases mem_insert.mp ha with e|e
      · rwa [e]
      exact (order a e).trans ij
    unfold B
    ring

lemma Path.cost_zero (path : Path s k z (univ.erase h) (1-(s h:ℝ)*z))
    (v : valid s k h) : cost s k h z = 0 := by
  let d := factor s k z
  let f (j : Fin (s h)) (a : Fin t) := if j.val < k a then (1:ℝ) else d a
  have dh : d h = 1 := by simp [d,factor,v.1]
  have eq : (∏ a, d a) = ∏ a ∈ univ.erase h, d a := by
    rw [← mul_prod_erase univ d (mem_univ h),dh,one_mul]
  have eq' (j : Fin (s h)) :
      (∏ a, f j a) = ∏ a ∈ univ.erase h, f j a := by
    have fh : f j h = 1 := by simp [f,dh]
    rw [← mul_prod_erase univ (f j) (mem_univ h),fh,one_mul]
  have a := path.balance v
  change z * (∑ j : Fin (s h), ∏ i ∈ univ.erase h, f j i) =
    (∏ i ∈ univ.erase h, d i)*((s h:ℝ)*z+(1-(s h:ℝ)*z)) at a
  change (∏ i, d i) - z * (∑ j : Fin (s h), ∏ i, f j i) = 0
  simp_rw [eq',eq]
  rw [a]
  ring

lemma Path.safe {n : ℕ} (path : Path s k z I E) (v : valid s k h) (zp : 0 < z) (zl : z < 1)
    (D : Fin t → Finset (Fin n)) (size : ∀ i, (D i).card = s i) :
    Safe (I.image D) z E := by
  induction path with
  | start =>
    rw [image_empty]
    exact safe_empty zl
  | @single I i E L _ _ _ al _ ih =>
    rw [image_insert]
    exact coloring_profile_projection_step zp zl ih (by rwa [size])
  | @pair I i j E L _ _ _ _ ij sz st tu lp pos test touch ih =>
    rw [image_insert,image_insert]
    have a := coloring_profile_projection_paired (R:=D i) (S:=D j) (L:=L) zp ih
    dsimp only at a
    rw [size,size] at a
    obtain ⟨cap,fin⟩ := ColoringVirtual.caps zp st (by linarith only [tu])
      (by linarith only [lp]) test ⟨k i,rfl⟩ ⟨k j,rfl⟩ pos
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij) zp.le)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (v.2.2 i)) zp.le)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (v.2.2 j)) zp.le) touch
    exact a sz st tu lp cap (by intro h; linarith only [fin h]) test

end
end ColoringSchedule

open ColoringSchedule ColoringAnchor Finset in
theorem coloring_profile_projection_schedule {t : ℕ} {s k : Fin t → ℕ} {z : ℝ} {h : Fin t}
    (size : ∀ i, 2 ≤ s i) (zp : 0 < z) (small : ∀ i, (s i:ℝ)*z < 1)
    (v : valid s k h) (path : ColoringSchedule.Path s k z (univ.erase h) (1-(s h:ℝ)*z)) :
    (∃ (n : ℕ) (A : Fin t → Finset (Fin n)), Function.Injective A ∧
      (∀ i, (A i).card = s i) ∧ univ.biUnion A = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z ∧ nested A) ∧
    ∀ (n : ℕ) (D : Fin t → Finset (Fin n)), (∀ i, (D i).card = s i) →
      ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r → z ≤ r := by
  have zl : z < 1 := by
    have a : (1:ℝ) ≤ s h := by exact_mod_cast (show 1 ≤ s h by have := size h; omega)
    linarith only [small h,mul_le_mul_of_nonneg_right a zp.le]
  have bound (n : ℕ) (D : Fin t → Finset (Fin n)) (sz : ∀ i, (D i).card = s i)
      (r : ℝ) (hr : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r) :
      z ≤ r := by
    have eq : univ.image D = insert (D h) ((univ.erase h).image D) := by
      rw [← image_insert,insert_erase (mem_univ h)]
    rw [eq] at hr
    exact (ColoringVirtual.Strong.of_safe zp zl (path.safe v zp zl D sz)).lower hr zp
      (by rw [sz])
  refine ⟨?_,bound⟩
  obtain ⟨n,A,r,inj,sz,cov,hr,ne,le⟩ :=
    coloring_profile_anchor_cost size zp (fun i => (small i).le) v (path.cost_zero v).le
  rw [le.antisymm (bound n A sz r hr)] at hr
  exact ⟨n,A,inj,sz,cov,hr,ne⟩
