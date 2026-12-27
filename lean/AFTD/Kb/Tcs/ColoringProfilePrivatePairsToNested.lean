import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileHittingToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileLayerCost
import AFTD.Kb.Tcs.ColoringProfileSupermodularToNested
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_private_pairs_to_nested

Topic: information   Node: 54e0a384bf9b

Provenance: original. Related work: OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Compare two successive whole-row deletions. A shared letter outside the anchor has exactly the two row indices as support. Its loss in the marginal is covered by retaining only pairs of private letters in the gain. This gives every elementary square inequality, hence row-set supermodularity above the anchor. Realign the layers of all remaining incidences after each step. This includes arbitrary cycles of pairs outside the anchor under the stated count condition.

Let t and n be natural numbers and A an indexed family of rows, one subset of Fin n for each i in Fin t. Let h be an index with |A i| ≤ |A h| for every i. Suppose the rows all have at least two letters and Finset.univ.biUnion A = Finset.univ. Let z be an independence radius of the covered graph of the set of rows of A. Suppose ColoringLayer.pairs A h and ColoringLayer.enough A h z hold. Explicitly every letter outside row h lies in at most two rows. For every pair i ≠ j, the number of letters belonging to both rows i and j but outside row h is at most z times the number of letters private to i times the number private to j. A private letter occurs only in the indicated row. Then there exist a natural number q, a family D of rows indexed by Fin t on Fin q, and a real r ≤ z such that D is injective, |D i| = |A i| for each i, Finset.univ.biUnion D = Finset.univ, and r is an independence radius of the covered graph of the set of rows of D. Moreover for every two letters x,y of Fin q each occurring in at least two rows of D, the set of indices i with x in D i is contained in the set of indices i with y in D i, or conversely.
-/

namespace ColoringLayer
open Finset
noncomputable section
variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {z : ℝ}
    {h : Fin t} {F : Finset (Fin t) → ℝ} {P : Finset (Fin t)}

def squares (h : Fin t) (F : Finset (Fin t) → ℝ) :=
  ∀ P i j, h ∈ P → i ∉ P → j ∉ P → i ≠ j →
    F (insert i P) + F (insert j P) ≤ F P + F (insert i (insert j P))

lemma marginal (sq : squares h F) (hp : h ∈ P) (Y : Finset (Fin t)) (i : Fin t)
    (iP : i ∉ P) (iy : i ∉ Y) :
    F (insert i P) - F P ≤ F (insert i (P ∪ Y)) - F (P ∪ Y) := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert j Y hj ih =>
    simp only [mem_insert,not_or] at iy
    rw [union_insert]
    by_cases jp : j ∈ P
    · rw [insert_eq_of_mem (mem_union_left Y jp)]
      exact ih iy.2
    refine (ih iy.2).trans ?_
    have q := sq (P ∪ Y) i j (mem_union_left Y hp) (by simp [iP,iy.2])
      (by simp [jp,hj]) iy.1
    linarith only [q]

lemma from_squares (sq : squares h F) : convexAbove h F := by
  intro X Y hx hy
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hxy : X ⊆ Y
    · rw [union_eq_right.mpr hxy,inter_eq_left.mpr hxy,add_comm]
    obtain ⟨i,hi,iy⟩ := not_subset.mp hxy
    have he : h ∈ X.erase i := mem_erase.mpr ⟨by intro e; exact iy (e ▸ hy),hx⟩
    have q := ih (X.erase i) (erase_ssubset hi) he
    have m := marginal sq he Y i (notMem_erase _ _) iy
    have ee : X.erase i ∩ Y = X ∩ Y := by ext; simp; grind
    rw [ee] at q
    rw [insert_erase hi,← insert_union,insert_erase hi] at m
    linarith only [m,q]

def lone (A : Fin t → Finset (Fin n)) (i : Fin t) :=
  (A i).filter (fun x => mark A x = {i})

def pairs (A : Fin t → Finset (Fin n)) (h : Fin t) :=
  ∀ x, x ∉ A h → (mark A x).card ≤ 2

def enough (A : Fin t → Finset (Fin n)) (h : Fin t) (z : ℝ) :=
  ∀ i j, i ≠ j → (((A i ∩ A j) \ A h).card:ℝ) ≤ z * (lone A i).card * (lone A j).card

lemma fresh {i : Fin t} (ip : i ∉ P) : lone A i ⊆ A i \ seen A P := by
  intro x hx
  obtain ⟨xi,m⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨xi,fun e => (show False from ?_)⟩
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp e
  have mem : j ∈ mark A x := by simp [mark,xj]
  rw [m,mem_singleton] at mem
  exact ip (mem ▸ hj)
lemma low (l : Law A F z) (hz : 0 < z) {i : Fin t} (ip : i ∉ P) :
    z * (lone A i).card * F (insert i P) ≤ F (insert i P) - F P := by
  have nn (S) : 0 ≤ F S := l.zero ▸ l.mono (empty_subset S)
  have e (x) (hx : x ∈ lone A i) : F (P ∪ mark A x) = F (insert i P) := by
    rw [(mem_filter.mp hx).2,union_singleton]
  have v : (∑ x ∈ lone A i, F (P ∪ mark A x)) ≤ ∑ x ∈ A i \ seen A P, F (P ∪ mark A x) :=
    sum_le_sum_of_subset_of_nonneg (fresh ip) (fun _ _ _ => nn _)
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul] at v
  linarith only [l.row P i, mul_le_mul_of_nonneg_left v hz.le]

lemma strong_gain (l : Law A F z) (hz : 0 < z) {i j : Fin t} (ip : i ∉ P) (jp : j ∉ P)
    (ne : i ≠ j) :
    z * (lone A i).card * (lone A j).card * F (insert i (insert j P)) ≤
      ∑ x ∈ (A i \ seen A P) \ A j, (F (insert j P ∪ mark A x) - F (P ∪ mark A x)) := by
  have sub : lone A i ⊆ (A i \ seen A P) \ A j := by
    intro x hx
    refine mem_sdiff.mpr ⟨fresh ip hx,fun h => (show False from ?_)⟩
    have m : j ∈ mark A x := by simp [mark,h]
    rw [(mem_filter.mp hx).2,mem_singleton] at m
    exact ne m.symm
  have e (x) (hx : x ∈ lone A i) :
      F (insert j P ∪ mark A x) - F (P ∪ mark A x) =
      F (insert i (insert j P)) - F (insert i P) := by
    rw [(mem_filter.mp hx).2,union_singleton,union_singleton]
  have v := low l hz (P := insert i P) (i := j) (by simp [jp,ne.symm])
  rw [insert_comm j i] at v
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun x =>
    F (insert j P ∪ mark A x) - F (P ∪ mark A x)) sub
    (fun x _ _ => sub_nonneg.mpr (l.mono (union_subset_union (subset_insert _ _) (Subset.refl _)))))
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) (lone A i).card)]

lemma weak_loss (l : Law A F z) (pr : pairs A h) (cost : enough A h z) (hp : h ∈ P)
    {i j : Fin t} (ne : i ≠ j) :
    (∑ x ∈ (A i \ seen A P) ∩ A j, F (P ∪ mark A x)) ≤
    z * (lone A i).card * (lone A j).card * F (insert i (insert j P)) := by
  let C := (A i \ seen A P) ∩ A j
  have sub : C ⊆ (A i ∩ A j) \ A h := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_sdiff.mp a
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨c,b⟩,fun e => d (mem_biUnion.mpr ⟨h,hp,e⟩)⟩
  have e (x) (hx : x ∈ C) : F (P ∪ mark A x) = F (insert i (insert j P)) := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (sub hx)
    have m : ({i,j} : Finset (Fin t)) ⊆ mark A x := by
      obtain ⟨a,b⟩ := mem_inter.mp u
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [mark, a, b]
    have k : ({i,j} : Finset (Fin t)) = mark A x :=
      eq_of_subset_of_card_le m (by simpa [ne] using pr x v)
    rw [← k,union_insert,union_singleton]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  have nn : 0 ≤ F (insert i (insert j P)) := by
    rw [← l.zero]
    exact l.mono (empty_subset _)
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card sub)).trans (cost i j ne)) nn

lemma private_bound (l : Law A F z) (hz : 0 < z) (pr : pairs A h) (cost : enough A h z) :
    convexAbove h F := by
  apply from_squares
  intro P i j hp ip jp ne
  have r := l.row (insert j P) i
  have e : A i \ seen A (insert j P) = (A i \ seen A P) \ A j := by
    rw [seen_ins]
    ext; simp; tauto
  rw [e] at r
  have q := l.row P i
  rw [← sum_inter_add_sum_sdiff (A i \ seen A P) (A j)] at q
  have b := (weak_loss l pr cost hp ne).trans (strong_gain l hz ip jp ne)
  rw [sum_sub_distrib] at b
  linarith only [q,r,mul_le_mul_of_nonneg_left b hz.le]
end
end ColoringLayer

open Finset ColoringLayer in
theorem coloring_profile_private_pairs_to_nested {t n : ℕ} (A : Fin t → Finset (Fin n))
    (h : Fin t) (top : ∀ i, (A i).card ≤ (A h).card)
    (size : ∀ i, 2 ≤ (A i).card) (cover : univ.biUnion A = univ)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z)
    (pr : pairs A h) (bound : enough A h z) :
    ∃ (q : ℕ) (D : Fin t → Finset (Fin q)) (r : ℝ),
      Function.Injective D ∧ (∀ i, (D i).card = (A i).card) ∧ univ.biUnion D = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r ∧
      (let B := fun x : Fin q => univ.filter (fun i : Fin t => x ∈ D i)
       ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x) ∧ r ≤ z := by
  apply coloring_profile_supermodular_to_nested A h top size cover hz
  exact fun W m => private_bound (law cover m) hz.1 pr bound
