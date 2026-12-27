import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_exposed

Topic: information   Node: 8141789c4d21

Provenance: original. Related work: OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Restrict the query bound to subsets of future letters. Positivity on arbitrary ordinary sets follows from the insertion bound on just the ordinary part of the inserted row. For the new subset bound move each unused letter into the ordinary set and note that both demotions only need the preceding future set. Only loads up to the number of letters in the new query set hitting the inserted row occur. Experiment 84387 tested the reduction in several orders.

Suppose F is a finite family of rows on Fin n, R an anchor and r an independence radius after inserting R into F. Suppose 0<z<1 and Exposed z F R E, with E≤1−|R|z. Then z≤r. The certificate Exposed builds F from the empty family with budget zero, remembering the union M of the anchor and all rows still to be inserted after the current row S. At scaled size s=|S|z, update the previous budget B to L subject to s<1, s+L≤1, L≤s+z and B+l≤(1−s+l)(L+l) only for grid loads l=jz through j=|M∩S|. The old certificate uses future set M∪S. Rows may be inserted in any order.
-/

namespace ColoringProjection
open Finset

def OnQueries {n : ℕ} (F : Finset (Finset (Fin n))) (M : Finset (Fin n)) (z E : ℝ) : Prop :=
  ∀ W, Rec F z W → (∀ G, 0 < W G) ∧ ∀ G Q, Disjoint G Q → Q ⊆ M → charge F W z G Q ≤ E

variable {n : ℕ} {F : Finset (Finset (Fin n))} {M G D I O : Finset (Fin n)}
    {z E : ℝ} {W : Finset (Fin n) → ℝ}

lemma toQueries (zp : 0 < z) (old : Safe F z E) (M : Finset (Fin n)) :
    OnQueries F M z E := by
  intro W r
  have pos := fun T => (old W r T).1
  refine ⟨pos,?_⟩
  intro G Q dis _
  have sub : G ⊆ univ \ Q := fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis hx⟩
  have copy := (old W r (univ \ Q)).2
  rw [show univ \ (univ \ Q) = Q by ext; simp] at copy
  refine le_trans ?_ copy
  unfold charge
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => sub_le_sub ((covMonotone zp r pos _ _ sub).1 y) le_rfl) zp.le

lemma restrictedCross (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (old : OnQueries F M z E) (gd : Disjoint G D)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O)
    (full : univ \ G = I ∪ D ∪ O) (cover : univ \ G ⊆ M) :
    cross F W z G D O ≤ (1-z)*(E-charge F W z G I-charge F W z G O) := by
  have seteq : univ \ (G ∪ D) = I ∪ O := by
    rw [show univ \ (G ∪ D) = (univ \ G) \ D by ext; simp,full]
    ext x
    have a : x ∈ I → x ∉ D := fun h => disjoint_left.mp di.symm h
    have b : x ∈ O → x ∉ D := fun h => disjoint_left.mp doo.symm h
    simp only [mem_sdiff,mem_union]
    tauto
  have sub : univ \ (G ∪ D) ⊆ M := by
    exact fun x hx => cover (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩)
  have bound := (old W r).2 (G ∪ D) (univ \ (G ∪ D)) (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) sub
  rw [seteq,split_charge io] at bound
  have lift := charge_mono (G := G) (D := D) (O := I) zp r (old W r).1
  refine le_trans (demote (O := O) zp r (old W r).1 gd) ?_
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr zl.le)
  linarith only [lift,bound]

set_option maxHeartbeats 1800000 in
lemma insertVar {R : Finset (Fin n)} (zp : 0 < z) (zl : z < 1)
    (old : OnQueries F (M ∪ R) z E) (ss : (R.card:ℝ)*z < 1) (f : ℕ → ℝ)
    (grid : ∀ k : ℕ, k ≤ (M ∩ R).card → ∃ L : ℝ, L ≤ f k ∧
      (R.card:ℝ)*z+L ≤ 1 ∧ L ≤ (R.card:ℝ)*z+z ∧
      ∀ j : ℕ, j ≤ k → E ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*L-((j:ℝ)*z)*((R.card:ℝ)*z-(j:ℝ)*z)) :
    ∀ W, Rec (insert R F) z W → (∀ G, 0 < W G) ∧
      ∀ G Q, Disjoint G Q → Q ⊆ M → charge (insert R F) W z G Q ≤ f (Q ∩ R).card := by
  intro W' r'
  obtain ⟨W,_,em,recW⟩ := coloring_profile_indep_recurrence F z
  have r : Rec F z W := ⟨em,recW⟩
  obtain ⟨pos,ok⟩ := old W r
  have small : E < 1 - (R.card:ℝ)*z := by
    obtain ⟨L,_,sl,ls,bound⟩ := grid 0 (Nat.zero_le _)
    have lo := bound 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at lo
    have n : 0 ≤ (R.card:ℝ)*z := by positivity
    by_cases h : (R.card:ℝ)*z = 0
    · rw [h] at lo ls ⊢
      linarith only [lo,ls,zl]
    have below : L < 1 := by linarith only [lt_of_le_of_ne n (Ne.symm h),sl]
    exact lo.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left below (sub_pos.mpr ss))
  have rem (G : Finset (Fin n)) :
      0 < 1-(((G ∩ R).card:ℝ)*z+charge F W z (G \ R) (G ∩ R)) := by
    have sep : Disjoint (G \ R) (G ∩ R) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
    have paid := ok _ _ sep (fun x hx => mem_union_right _ (mem_inter.mp hx).2)
    have cnt : ((G ∩ R).card:ℝ)*z ≤ (R.card:ℝ)*z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le
    linarith only [cnt,paid,small]
  have pp (G) : 0 < W' G := by
    rw [eval_row r r' pos]
    exact mul_pos (rem G) (pos _)
  suffices allG : ∀ G, univ \ G ⊆ M →
      charge (insert R F) W' z G (univ \ G) ≤ f ((univ \ G) ∩ R).card by
    refine ⟨pp,?_⟩
    intro G Q dis hm
    have sub : G ⊆ univ \ Q := fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis hx⟩
    have eq : univ \ (univ \ Q) = Q := by ext; simp
    have copy := allG (univ \ Q) (by rw [eq]; exact hm)
    rw [eq] at copy
    refine le_trans ?_ copy
    unfold charge
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ => sub_le_sub ((covMonotone zp r' pp _ _ sub).1 y) le_rfl) zp.le
  intro G hm
  let T := G \ R
  let Q := univ \ G
  let I := Q ∩ R
  let O := Q \ R
  let D := G ∩ R
  obtain ⟨gd,go,gi,doo,di,io,full,card⟩ := partitions G R
  change Disjoint T D at gd
  change Disjoint T O at go
  change Disjoint T I at gi
  change Disjoint D O at doo
  change Disjoint D I at di
  change Disjoint I O at io
  change univ \ T = I ∪ D ∪ O at full
  change I.card + D.card = R.card at card
  have cover : univ \ T ⊆ M ∪ R := by
    intro x hx
    by_cases h : x ∈ R
    · exact mem_union_right _ h
    exact mem_union_left _ (hm (mem_sdiff.mpr ⟨mem_univ _,fun a =>
      (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨a,h⟩)⟩))
  have mm := restrictedCross zp zl r old gd doo di io full cover
  have nn := restrictedCross zp zl r old go doo.symm io.symm di.symm
    (by rw [full,union_right_comm]) cover
  rw [cross_reverse] at nn
  have paid := ok T (univ \ T) (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) cover
  have sep : Disjoint (I ∪ D) O := disjoint_union_left.mpr ⟨io,doo⟩
  rw [full,split_charge sep,split_charge di.symm] at paid
  have kn : I.card ≤ (M ∩ R).card := card_le_card fun x hx =>
    mem_inter.mpr ⟨hm (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  obtain ⟨L,lf,sl,ls,bound⟩ := grid I.card kn
  have cut : (I.card:ℝ)*z + (D.card:ℝ)*z = (R.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,card]
  have xn := nonneg_charge zp r pos T D
  have yn := nonneg_charge zp r pos T O
  have dp : 0 ≤ (D.card:ℝ)*z := by positivity
  have sub : (R.card:ℝ)*z - (I.card:ℝ)*z = (D.card:ℝ)*z := by linarith only [cut]
  refine le_trans ?_ lf
  apply coloring_profile_projection_grid (k := I.card) (s := (R.card:ℝ)*z) zp
    (by linarith only [cut,dp]) sl ls xn yn paid mm nn
  · rw [sub]; exact rem G
  · rw [sub]; exact (eval_queries r r' pos G (pp G)).le
  exact bound

end ColoringProjection

namespace ColoringProjection
open Finset

def Cap {n : ℕ} (z E L : ℝ) (R M : Finset (Fin n)) : Prop :=
  (R.card:ℝ)*z < 1 ∧ (R.card:ℝ)*z+L ≤ 1 ∧ L ≤ (R.card:ℝ)*z+z ∧
  ∀ j : ℕ, j ≤ (M ∩ R).card →
    E ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*L - ((j:ℝ)*z)*((R.card:ℝ)*z-(j:ℝ)*z)

inductive Exposed {n : ℕ} (z : ℝ) : Finset (Finset (Fin n)) → Finset (Fin n) → ℝ → Prop
  | empty {M : Finset (Fin n)} : Exposed z ∅ M 0
  | add {F : Finset (Finset (Fin n))} {M R : Finset (Fin n)} {E L : ℝ} :
      Exposed z F (M ∪ R) E → Cap z E L R M → Exposed z (insert R F) M L

end ColoringProjection

namespace ColoringProjection
open Finset

lemma insertCap {n : ℕ} {F : Finset (Finset (Fin n))} {M R : Finset (Fin n)} {z E L : ℝ}
    (zp : 0 < z) (zl : z < 1) (old : OnQueries F (M ∪ R) z E)
    (al : Cap z E L R M) : OnQueries (insert R F) M z L := by
  obtain ⟨ss,sl,ls,grid⟩ := al
  exact insertVar zp zl old ss (fun _ => L)
    (fun k hk => ⟨L,le_rfl,sl,ls,fun j hj => grid j (hj.trans hk)⟩)

lemma exposed_queries {n : ℕ} {F : Finset (Finset (Fin n))} {M : Finset (Fin n)} {z E : ℝ}
    (zp : 0 < z) (zl : z < 1) (bd : Exposed z F M E) : OnQueries F M z E := by
  induction bd with
  | empty => exact toQueries zp (safe_empty zl) _
  | add _ al ih => exact insertCap zp zl ih al

lemma exposed_bound {n : ℕ} {F : Finset (Finset (Fin n))} {R : Finset (Fin n)} {z E : ℝ}
    (hz : IsGraphIndepRadius (coloring_profile_covered_graph (insert R F)) z)
    (zl : z < 1) (bd : Exposed z F R E) : 1 - (R.card:ℝ)*z ≤ E := by
  classical
  obtain ⟨W,_,hw⟩ := coloring_profile_indep_recurrence F z
  obtain ⟨W',ev,hw'⟩ := coloring_profile_indep_recurrence (insert R F) z
  have r : Rec F z W := hw
  have r' : Rec (insert R F) z W' := hw'
  obtain ⟨pos,cap⟩ := exposed_queries hz.1 zl bd W r
  have eq := eval_row r r' pos univ
  have zero : W' univ = 0 := ev.trans hz.2.1
  rw [zero,univ_inter] at eq
  have tight := (mul_eq_zero.mp eq.symm).resolve_right (pos (univ \ R)).ne'
  have dis : Disjoint (univ \ R) R :=
    disjoint_left.mpr fun _ hx hr => (mem_sdiff.mp hx).2 hr
  have bound := cap (univ \ R) R dis (fun _ hx => hx)
  linarith only [tight,bound]

lemma exposed_shrink {n : ℕ} {F : Finset (Finset (Fin n))} {M : Finset (Fin n)}
    {z E q : ℝ} (zp : 0 < z) (bd : Exposed z F M E) (qp : 0 < q) (qb : q ≤ 1) :
    0 ≤ E ∧ Exposed (q*z) F M (q*E) := by
  induction bd with
  | empty => rw [mul_zero]; exact ⟨le_rfl,Exposed.empty⟩
  | @add F M R E L bd al ih =>
    obtain ⟨ss,sl,ls,grid⟩ := al
    have bound := grid 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at bound
    have ln : 0 ≤ L := by
      by_contra! neg
      exact (not_lt.mpr (ih.1.trans bound)) (mul_neg_of_pos_of_neg (sub_pos.mpr ss) neg)
    have sz := mul_le_mul_of_nonneg_right qb (show 0 ≤ (R.card:ℝ)*z by positivity)
    refine ⟨ln,Exposed.add ih.2 ⟨?_,?_,?_,?_⟩⟩
    · linarith only [sz,ss]
    · linarith only [sz,sl,mul_le_mul_of_nonneg_right qb ln]
    · linarith only [mul_le_mul_of_nonneg_left ls qp.le]
    intro j hj
    have jr : j ≤ R.card := hj.trans (card_le_card inter_subset_right)
    have lo : 0 ≤ (R.card:ℝ)*z - (j:ℝ)*z :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr jr) zp.le)
    have room : 0 ≤ q*(1-q)*((R.card:ℝ)*z-(j:ℝ)*z)*(L+(j:ℝ)*z) :=
      mul_nonneg (mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qb)) lo) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (grid j hj) qp.le,room]

end ColoringProjection

open ColoringProjection Finset in
theorem coloring_profile_projection_exposed {n : ℕ} {F : Finset (Finset (Fin n))}
    {R : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert R F)) r)
    (zp : 0 < z) (zl : z < 1) (bd : Exposed z F R E) (target : E ≤ 1 - (R.card:ℝ)*z) :
    z ≤ r := by
  by_contra! lt
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr lt
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  have b := (exposed_shrink zp bd qp qb.le).2
  rw [eq] at b
  have lb := exposed_bound hr (lt.trans zl) b
  rw [← eq] at lb
  linarith only [lb,mul_le_mul_of_nonneg_left target qp.le,qb]
