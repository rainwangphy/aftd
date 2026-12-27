import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileExistsRadius
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileShortDeletionBound

/-!
# coloring_profile_anchor_cost

Topic: information   Node: 87d2ab3e940f

Provenance: helper lemma. OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. Realization step for chains in the OP-3937 technique note, section on unequal rows.

Let every prescribed size s_i be at least two and z positive with s_i z ≤ 1. Fix an anchor h with k_h = s_h and natural counts k_i ≤ min(s_i,s_h). Put d_i = 1−(s_i−k_i)z. If the product of all d_i minus z times the sum over 0 ≤ j < s_h of the products of d_i over k_i ≤ j is nonpositive, there are distinct rows of the prescribed sizes covering some alphabet, with nested shared supports and first independence radius at most z.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option maxHeartbeats 700000 in
open Finset in
theorem coloring_profile_anchor_construct {t : ℕ} (h : Fin t)
    (s : Fin t → ℕ) (k : Fin t → ℕ) (hk : k h = s h)
    (he : ∀ i, k i ≤ s h) (hp : ∀ i, i ≠ h → k i < s i) :
    ∃ (n : ℕ) (A : Fin t → Finset (Fin n)) (f : Fin (s h) → Fin n),
      Function.Injective A ∧ (∀ i, (A i).card = s i) ∧
      Finset.univ.biUnion A = Finset.univ ∧ Function.Injective f ∧
      Finset.univ.image f = A h ∧ (∀ i j, f j ∈ A i ↔ j.val < k i) ∧
      (∀ i j, i ≠ j → A i ∩ A j ⊆ A h) := by
  classical
  let n := Fintype.card (Fin (s h) ⊕ (Σ i : Fin t, Fin (s i - k i)))
  let e : (Fin (s h) ⊕ (Σ i : Fin t, Fin (s i - k i))) ≃ Fin n :=
    Fintype.equivFin _
  let f : Fin (s h) → Fin n := fun x => e (Sum.inl x)
  let u (i : Fin t) (x : Fin (k i)) := f (x.castLE (he i))
  let g (i : Fin t) (x : Fin (s i - k i)) := e (Sum.inr ⟨i,x⟩)
  let A (i : Fin t) := univ.image (u i) ∪ univ.image (g i)
  have fi : Function.Injective f := by
    intro x y a
    exact Sum.inl.inj (e.injective a)
  have ui (i : Fin t) : Function.Injective (u i) := by
    intro x y a
    exact Fin.castLE_injective (he i) (fi a)
  have gi (i : Fin t) : Function.Injective (g i) := by
    intro x y a
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (e.injective a))).2
  have owner (i j : Fin t) (x : Fin (s i - k i)) (y : Fin (s j - k j))
      (a : g i x = g j y) : i = j :=
    (Sigma.mk.inj (Sum.inr.inj (e.injective a))).1
  have sep (x : Fin (s h)) (i : Fin t) (y : Fin (s i - k i)) :
      f x ≠ g i y := by
    intro a
    have b : (Sum.inl x : Fin (s h) ⊕ (Σ i : Fin t, Fin (s i - k i))) =
        Sum.inr ⟨i,y⟩ := e.injective a
    cases b
  have letters (x : Fin n) : (∃ j, f j = x) ∨ (∃ i j, g i j = x) := by
    obtain ⟨v,rfl⟩ := e.surjective x
    rcases v with j | ⟨i,j⟩
    · exact Or.inl ⟨j,rfl⟩
    · exact Or.inr ⟨i,j,rfl⟩
  have marked (i : Fin t) (x : Fin (s h)) : f x ∈ A i ↔ x.val < k i := by
    constructor
    · intro a
      rcases mem_union.mp a with b|b
      · obtain ⟨y,_,c⟩ := mem_image.mp b
        have eq : y.castLE (he i) = x := fi c
        rw [←eq]
        exact y.isLt
      obtain ⟨y,_,c⟩ := mem_image.mp b
      exact (sep x i y c.symm).elim
    · intro a
      exact mem_union_left _ (mem_image.mpr ⟨⟨x.val,a⟩,mem_univ _,rfl⟩)
  have fresh (i : Fin t) (x : Fin (s i - k i)) (j : Fin t) :
      g i x ∈ A j ↔ i = j := by
    constructor
    · intro a
      rcases mem_union.mp a with b|b
      · obtain ⟨y,_,c⟩ := mem_image.mp b
        exact (sep (y.castLE (he j)) i x c).elim
      obtain ⟨y,_,c⟩ := mem_image.mp b
      exact owner i j x y c.symm
    · rintro rfl
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  have size (i : Fin t) : (A i).card = s i := by
    have d : Disjoint (univ.image (u i)) (univ.image (g i)) := by
      apply disjoint_left.mpr
      intro x a b
      obtain ⟨y,_,rfl⟩ := mem_image.mp a
      obtain ⟨v,_,c⟩ := mem_image.mp b
      exact sep (y.castLE (he i)) i v c.symm
    have le : k i ≤ s i := by
      by_cases a : i = h
      · rw [a]
        exact hk.le
      exact (hp i a).le
    dsimp only [A]
    rw [card_union_of_disjoint d, card_image_of_injective _ (ui i),
      card_image_of_injective _ (gi i), card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le le]
  have anchor (x : Fin (s h)) : f x ∈ A h := by
    apply (marked h x).mpr
    rw [hk]
    exact x.isLt
  have distinguish (i j : Fin t) (a : i ≠ h) (b : A i = A j) : i = j := by
    let x : Fin (s i - k i) := ⟨0,Nat.sub_pos_of_lt (hp i a)⟩
    apply (fresh i x j).mp
    rw [←b]
    exact (fresh i x i).mpr rfl
  refine ⟨n,A,f,?_,size,?_,fi,?_,marked,?_⟩
  · intro i j b
    by_cases a : i = h
    · by_cases c : j = h
      · exact a.trans c.symm
      exact (distinguish j i c b.symm).symm
    exact distinguish i j a b
  · apply eq_univ_of_forall
    intro x
    rcases letters x with ⟨j,rfl⟩ | ⟨i,j,rfl⟩
    · exact mem_biUnion.mpr ⟨h,mem_univ _,anchor j⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,(fresh i j i).mpr rfl⟩
  · apply eq_of_subset_of_card_le
    · intro x a
      obtain ⟨j,_,rfl⟩ := mem_image.mp a
      exact anchor j
    apply le_of_eq
    rw [size, card_image_of_injective _ fi, card_univ, Fintype.card_fin]
  · intro i j ne x a
    rcases letters x with ⟨v,rfl⟩ | ⟨l,v,rfl⟩
    · exact anchor v
    obtain ⟨b,c⟩ := mem_inter.mp a
    exact (ne (((fresh l v i).mp b).symm.trans ((fresh l v j).mp c))).elim

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringAnchorEval
open Finset

variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {h : Fin t}

/-- Each symbol outside the anchor occurs in at most one row. -/
lemma private_row (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h)
    {x : Fin n} {i : Fin t} (hx : x ∉ A h) (hi : x ∈ A i) :
    (univ.image A).filter (fun J => x ∈ J) = {A i} := by
  ext J
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hJ, hxJ⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hJ
    have e : j = i := by
      by_contra ne
      exact hx (hit j i ne (mem_inter.mpr ⟨hxJ, hi⟩))
    rw [e]
  · rintro rfl
    exact ⟨mem_image_of_mem _ (mem_univ _), hi⟩

/-- On the complement of the anchor, all remaining row choices are independent. -/
lemma off_anchor (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h)
    {z : ℝ} {W : Finset (Fin n) → ℝ} (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ ((univ.image A).filter (fun J => x ∈ J)).biUnion id))
    (T : Finset (Fin n)) (hoff : ∀ x ∈ T, x ∉ A h) :
    W T = ∏ i, (1 - ((T ∩ A i).card : ℝ) * z) := by
  have hp : ∀ I ∈ univ.image A, ∀ x ∈ T, x ∈ I →
      (univ.image A).filter (fun J => x ∈ J) = {I} := by
    intro I hI x hx hxi
    obtain ⟨i, _, rfl⟩ := mem_image.mp hI
    exact private_row hit (hoff x hx) hxi
  have hc : (univ.image A).biUnion id = univ := by
    rw [image_biUnion]
    exact cov
  have he : T \ (univ.image A).biUnion id = ∅ := by
    rw [hc]
    ext x
    simp
  rw [ColoringShort.isolated recW T _ hp, he, hem, mul_one, prod_image inj.injOn]

end ColoringAnchorEval

open Finset ColoringAnchorEval in
theorem coloring_profile_anchor_eval {n t : ℕ} (A : Fin t → Finset (Fin n)) (h : Fin t)
    (inj : Function.Injective A) (cov : Finset.univ.biUnion A = Finset.univ)
    (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h) (z : ℝ) :
    let G := coloring_profile_covered_graph (Finset.univ.image A)
    letI : DecidableRel G.Adj := Classical.decRel _
    let d := fun i => 1 - ((A i \ A h).card : ℝ) * z
    (graph_indep_poly G).eval (-z) = (∏ i, d i) -
      z * ∑ x ∈ A h, ∏ i, if x ∈ A i then (1 : ℝ) else d i := by
  classical
  let d := fun i => 1 - ((A i \ A h).card : ℝ) * z
  let N (x : Fin n) := ((univ.image A).filter (fun J => x ∈ J)).biUnion id
  obtain ⟨W, hw, hem, recW⟩ := coloring_profile_indep_recurrence (univ.image A) z
  have ha : A h ∈ univ.image A := mem_image_of_mem _ (mem_univ _)
  have base : W (univ \ A h) = ∏ i, d i := by
    rw [off_anchor inj cov hit hem recW (univ \ A h) (fun _ hx => (mem_sdiff.mp hx).2)]
    refine prod_congr rfl fun i _ => ?_
    have e : (univ \ A h) ∩ A i = A i \ A h := by
      ext x
      simp [and_comm]
    simp only [e, d]
  have chosen (x : Fin n) (hx : x ∈ A h) :
      W (univ \ N x) = ∏ i, if x ∈ A i then (1 : ℝ) else d i := by
    have off (y : Fin n) (hy : y ∈ univ \ N x) : y ∉ A h := by
      intro hyh
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨A h, mem_filter.mpr ⟨ha, hx⟩, hyh⟩)
    rw [off_anchor inj cov hit hem recW _ off]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : x ∈ A i
    · have e : (univ \ N x) ∩ A i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy', hyi⟩ := mem_inter.mp hy
        exact (mem_sdiff.mp hy').2 (mem_biUnion.mpr
          ⟨A i, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hi⟩, hyi⟩)
      rw [e, if_pos hi]
      simp
    · have e : (univ \ N x) ∩ A i = A i \ A h := by
        ext y
        rw [mem_inter]
        constructor
        · exact fun hy => mem_sdiff.mpr ⟨hy.2, off y hy.1⟩
        · intro hm'
          obtain ⟨hyi, hyh⟩ := mem_sdiff.mp hm'
          refine ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hyi⟩
          intro hy
          obtain ⟨J, hJ, hyJ⟩ := mem_biUnion.mp hy
          obtain ⟨hm, hxJ⟩ := mem_filter.mp hJ
          have hj : J ∈ (univ.image A).filter (fun K => y ∈ K) :=
            mem_filter.mpr ⟨hm, hyJ⟩
          rw [private_row hit hyh hyi, mem_singleton] at hj
          exact hi (hj ▸ hxJ)
      simp only [if_neg hi, e, d]
  refine hw.symm.trans ?_
  rw [coloring_profile_row_recurrence recW univ (A h) ha, univ_inter, base]
  exact congrArg (fun s : ℝ => (∏ i, d i) - z * s) (sum_congr rfl chosen)

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringAnchor
noncomputable section
open Finset
variable {n t m : ℕ} {A : Fin t → Finset (Fin n)} {h : Fin t}
  {s k : Fin t → ℕ} {z : ℝ}

def cost (s k : Fin t → ℕ) (h : Fin t) (z : ℝ) : ℝ :=
  let d := fun i => 1-((s i - k i : ℕ):ℝ)*z
  (∏ i, d i) - z * ∑ j : Fin (s h), ∏ i, if j.val < k i then (1:ℝ) else d i

def valid (s k : Fin t → ℕ) (h : Fin t) : Prop :=
  k h = s h ∧ (∀ i, k i ≤ s h) ∧ ∀ i, k i ≤ s i

def proper (s k : Fin t → ℕ) (h : Fin t) : Prop :=
  k h = s h ∧ (∀ i, k i ≤ s h) ∧ ∀ i, i ≠ h → k i < s i

def nested (A : Fin t → Finset (Fin n)) : Prop :=
  let B := fun x : Fin n => univ.filter (fun i : Fin t => x ∈ A i)
  ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x

lemma avoidDuplicate (size : ∀ i, 2 ≤ s i) (limit : ∀ i, (s i : ℝ)*z ≤ 1)
    (v : valid s k h) (neg : cost s k h z ≤ 0) :
    ∃ l, proper s l h ∧ cost s l h z ≤ 0 := by
  classical
  let Q (i : Fin t) := i ≠ h ∧ k i = s i
  let l i := if Q i then 0 else k i
  let e i : ℝ := if Q i then 1-s i*z else 1
  have en (i) : 0 ≤ e i := by
    unfold e
    split
    · exact sub_nonneg.mpr (limit i)
    exact zero_le_one
  refine ⟨l,⟨by simp [l,Q,v.1],?_,?_⟩,?_⟩
  · intro i
    unfold l
    split
    · omega
    exact v.2.1 i
  · intro i hi
    have := v.2.2 i
    have := size i
    unfold l Q
    split <;> omega
  have eq : cost s l h z = (∏ i, e i) * cost s k h z := by
    unfold cost
    dsimp only
    rw [mul_sub, ← prod_mul_distrib, mul_left_comm (∏ i, e i) z]
    congr 1
    · apply prod_congr rfl
      intro i _
      by_cases c : Q i
      · simp [l,e,c,c.2]
      simp [l,e,c]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases c : Q i
    · simp [l,e,c,c.2]
    simp [l,e,c]
  rw [eq]
  exact mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun i _ => en i) neg

lemma marks {f : Fin m → Fin n} (fi : Function.Injective f)
    (im : univ.image f = A h) (mark : ∀ i j, f j ∈ A i ↔ j.val < k i)
    (le : ∀ i, k i ≤ m) (i) : (A i ∩ A h).card = k i := by
  let g (j : Fin (k i)) := f (j.castLE (le i))
  have gi : Function.Injective g := fun _ _ e => Fin.castLE_injective (le i) (fi e)
  have eq : A i ∩ A h = univ.image g := by
    rw [← im]
    ext a
    constructor
    · intro u
      obtain ⟨b,c⟩ := mem_inter.mp u
      obtain ⟨j,_,rfl⟩ := mem_image.mp c
      exact mem_image.mpr ⟨⟨j.val,(mark i j).mp b⟩,mem_univ _,rfl⟩
    intro u
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    exact mem_inter.mpr ⟨(mark i _).mpr j.isLt,mem_image_of_mem f (mem_univ _)⟩
  rw [eq,card_image_of_injective _ gi,card_univ,Fintype.card_fin]

lemma sorted {f : Fin m → Fin n} (im : univ.image f = A h)
    (mark : ∀ i j, f j ∈ A i ↔ j.val < k i)
    (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h) : nested A := by
  let B (x : Fin n) := univ.filter (fun i : Fin t => x ∈ A i)
  have shared (x) (a : 2 ≤ (B x).card) : ∃ j, f j = x := by
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp a
    have p := hit i j d (mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩)
    rw [← im] at p
    obtain ⟨l,_,e⟩ := mem_image.mp p
    exact ⟨l,e⟩
  have anti (i j : Fin m) (ij : i.val ≤ j.val) : B (f j) ⊆ B (f i) := by
    intro l p
    exact mem_filter.mpr ⟨mem_univ _,(mark l _).mpr
      (lt_of_le_of_lt ij ((mark l _).mp (mem_filter.mp p).2))⟩
  intro x y a b
  obtain ⟨i,rfl⟩ := shared x a
  obtain ⟨j,rfl⟩ := shared y b
  exact (le_total j.val i.val).imp (anti j i) (anti i j)


lemma rule {f : Fin (s h) → Fin n} (inj : Function.Injective A)
    (sz : ∀ i, (A i).card = s i) (cov : univ.biUnion A = univ)
    (fi : Function.Injective f) (im : univ.image f = A h)
    (mark : ∀ i j, f j ∈ A i ↔ j.val < k i)
    (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h)
    (le : ∀ i, k i ≤ s h) (z : ℝ) :
    let G := coloring_profile_covered_graph (univ.image A)
    letI : DecidableRel G.Adj := Classical.decRel _
    (graph_indep_poly G).eval (-z) = cost s k h z := by
  have eq := coloring_profile_anchor_eval A h inj cov hit z
  dsimp only at eq ⊢
  have d (i) : (A i \ A h).card = s i - k i := by
    have u := card_sdiff_add_card_inter (A i) (A h)
    rw [marks fi im mark le,sz] at u
    omega
  rw [eq]
  simp only [cost,d]
  rw [← im,sum_image fi.injOn]
  simp only [mark]

end
end ColoringAnchor

open Finset ColoringAnchor in
theorem coloring_profile_anchor_cost {t : ℕ} {s k : Fin t → ℕ} {h : Fin t} {z : ℝ}
    (size : ∀ i, 2 ≤ s i) (hz : 0 < z) (limit : ∀ i, (s i : ℝ)*z ≤ 1)
    (v : ColoringAnchor.valid s k h) (neg : ColoringAnchor.cost s k h z ≤ 0) :
    ∃ (n : ℕ) (A : Fin t → Finset (Fin n)) (r : ℝ), Function.Injective A ∧
      (∀ i, (A i).card = s i) ∧ univ.biUnion A = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) r ∧
      ColoringAnchor.nested A ∧ r ≤ z := by
  obtain ⟨l,⟨lk,le,lp⟩,w⟩ := ColoringAnchor.avoidDuplicate size limit v neg
  obtain ⟨n,A,f,inj,sz,cov,fi,im,mark,hit⟩ := coloring_profile_anchor_construct h s l lk le lp
  have np : 0 < n := by
    have b := (A h).card_le_univ
    rw [sz,Fintype.card_fin] at b
    have := size h
    omega
  obtain ⟨r,hr⟩ := coloring_profile_exists_radius np (univ.image A)
  refine ⟨n,A,r,inj,sz,cov,hr,ColoringAnchor.sorted im mark hit,?_⟩
  by_contra! lt
  have e := ColoringAnchor.rule inj sz cov fi im mark hit le z
  exact ((hr.2.2 z hz.le lt).trans_le (e.le.trans w)).false
