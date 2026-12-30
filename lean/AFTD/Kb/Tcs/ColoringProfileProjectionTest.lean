import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching
import AFTD.Kb.Tcs.ColoringProfileProjectionKernel
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph

/-!
# coloring_profile_projection_test

Topic: information   Node: 29582c740b4e

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and the ordered block test. The growth formula in arXiv:2612.27023 and the bounded-size regime of arXiv:2612.29650, Theorem 11. Extends the earlier three-row projection by squarefree subset convolution. See state/campaigns/color3473/Projection.md.

Suppose 0 < z < 1, L+z < 1 and ColoringProjection.Safe F z E. Let R be m new rows indexed by Fin m and let s on Fin (m+1) bound their scaled lengths from above at the successor indices. Reserve position 0 for a query of arbitrary size. If ColoringKernel.test s 0 z E L holds then Safe (F ∪ rows R) z L. The scalar test uses integer counts k of supports. Extra weights w are nonnegative on families C of disjoint nonempty supports with positive counts. For every set B of support classes, the sum of w(C)/(1−z)^(|C|−1) on families with exactly one member in B must be at most E. The test bounds the matching recurrence with nominal weights zk plus the grouped extras by comparing its full value against its value with the query deleted.
-/

namespace ColoringKernel
noncomputable section
open Finset ColoringDiff ColoringProjection ColoringScan
variable {n m : ℕ} {J : Fin m → Finset (Fin n)} {G D : Finset (Fin n)}
  {z E L : ℝ} {h : SetFn n}

def single (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (f : Fin n → ℝ) :
    SetFn m := fun U => ∑ x ∈ D, if hits J {x} = U then f x else 0

lemma single_sum (J : Fin m → Finset (Fin n)) (D : Finset (Fin n))
    (f : Fin n → ℝ) (g : SetFn m) :
    ∑ U, single J D f U * g U = ∑ x ∈ D, f x * g (hits J {x}) := by
  simp only [single,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (hits J {x}) (mem_univ _)]
  · simp
  · exact fun U _ he => if_neg he.symm

lemma single_const (J : Fin m → Finset (Fin n)) (D : Finset (Fin n))
    (z : ℝ) (U : Finset (Fin m)) :
    single J D (fun _ => z) U = ((D.filter fun x => hits J {x} = U).card:ℝ) * z := by
  simp [single,← sum_filter]

lemma single_through (J : Fin m → Finset (Fin n)) (D : Finset (Fin n))
    (z : ℝ) (i : Fin m) :
    through (single J D (fun _ => z)) i = ((D ∩ J i).card:ℝ) * z := by
  have eq := single_sum J D (fun _ => z) (fun U => if i ∈ U then 1 else 0)
  have filt : D.filter (fun x => x ∈ J i) = D ∩ J i := by ext; simp
  simp only [mul_ite,mul_one,mul_zero,hit1,← sum_filter,filt,sum_const,nsmul_eq_mul] at eq
  simpa [through,← sum_filter] using eq

lemma one_term (J : Fin m → Finset (Fin n)) (D : Finset (Fin n))
    (h : SetFn n) (U : Finset (Fin m)) :
    single J D (fun x => h {x}) U =
    ∑ t ∈ D.powerset, if hits J t = U then (if t.card = 1 then ok (rows J) h t else 0) else 0 := by
  simp only [← ite_and,← sum_filter,single]
  refine sum_bij (fun x _ => {x}) ?_ ?_ ?_ ?_
  · intro x hx
    simp [(mem_filter.mp hx).1,(mem_filter.mp hx).2]
  · intro x _ y _ hxy
    simpa using hxy
  · intro t ht
    obtain ⟨hd,ht',hc⟩ := mem_filter.mp ht
    obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact ⟨x,mem_filter.mpr ⟨mem_powerset.mp hd (mem_singleton_self _),ht'⟩,rfl⟩
  · intro x _
    simp [ok,clean]


abbrev Family (m : ℕ) := Finset (Finset (Fin m))

def nominal (k : Finset (Fin m) → ℕ) (z : ℝ) : SetFn m :=
  fun U => (k U:ℝ) * z

def available (k : Finset (Fin m) → ℕ) (C : Family m) : Prop :=
  (∀ U ∈ C, U.Nonempty ∧ 0 < k U) ∧
  ∀ U ∈ C, ∀ V ∈ C, U ≠ V → Disjoint U V

def cuts (z E : ℝ) (k : Finset (Fin m) → ℕ) (w : Family m → ℝ) : Prop :=
  (∀ C, 0 ≤ w C) ∧ (∀ C, w C ≠ 0 → available k C) ∧
  ∀ B : Family m, (∑ C : Family m,
    if (C ∩ B).card = 1 then w C / (1-z)^(C.card-1) else 0) ≤ E

def effective (z : ℝ) (k : Finset (Fin m) → ℕ) (w : Family m → ℝ) : SetFn m :=
  fun U => nominal k z U + ∑ C, if C.biUnion id = U then w C else 0

def test (s : Fin m → ℝ) (i : Fin m) (z E L : ℝ) : Prop :=
  ∀ (k : Finset (Fin m) → ℕ) (w : Family m → ℝ) (P : SetFn m),
    cuts z E k w →
    (∀ j, j ≠ i → through (nominal k z) j ≤ s j) →
    matching (effective z k w) P →
    (1-L-through (nominal k z) i) * P (univ.erase i) ≤ P univ

def classes (J : Fin m → Finset (Fin n)) (t : Finset (Fin n)) : Family m :=
  t.image (fun x => hits J {x})

def numbers (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (U : Finset (Fin m)) :=
  (D.filter fun x => hits J {x} = U).card

def surplus (J : Fin m → Finset (Fin n)) (z : ℝ) (h : SetFn n) : SetFn n :=
  fun t => ok (rows J) h t - (if t.card = 1 then z else 0)

def bucket (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (f : SetFn n)
    (C : Family m) : ℝ :=
  ∑ t ∈ D.powerset, if classes J t = C then f t else 0

lemma bucket_sum (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (f : SetFn n)
    (p : Family m → ℝ) :
    (∑ C, bucket J D f C * p C) = ∑ t ∈ D.powerset, f t * p (classes J t) := by
  simp only [bucket,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single_of_mem (classes J t) (mem_univ _)]
  · simp
  · exact fun U _ ne => if_neg ne.symm

lemma disj_hits {t : Finset (Fin n)} (c : clean (rows J) t)
    {x y} (hx : x ∈ t) (hy : y ∈ t) (ne : x ≠ y) :
    Disjoint (hits J {x}) (hits J {y}) := by
  refine disjoint_left.mpr fun a hi hj => ?_
  have ax := (hit1 J x a).mp hi
  have ay := (hit1 J y a).mp hj
  exact (c x hx y hy ne
    (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem J (mem_univ a),ax⟩,ay⟩)).elim

lemma classes_card (touch : touchAll J D) {t : Finset (Fin n)} (sub : t ⊆ D)
    (c : clean (rows J) t) : (classes J t).card = t.card := by
  refine card_image_of_injOn ?_
  intro x hx y hy e
  by_contra ne
  obtain ⟨i,p⟩ := touch x (sub hx)
  have h : i ∈ hits J {x} := (hit1 J x i).mpr p
  change hits J {x} = hits J {y} at e
  exact disjoint_left.mp (disj_hits c hx hy ne) h (e ▸ h)

lemma good_classes (touch : touchAll J D) {t : Finset (Fin n)} (sub : t ⊆ D)
    (c : clean (rows J) t) : available (numbers J D) (classes J t) := by
  constructor
  · intro U hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨i,p⟩ := touch x (sub hx)
    exact ⟨⟨i,(hit1 J x i).mpr p⟩,card_pos.mpr ⟨x,mem_filter.mpr ⟨sub hx,rfl⟩⟩⟩
  · intro U hu V hv ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact disj_hits c hx hy (fun e => ne (by rw [e]))

lemma sum_classes (J : Fin m → Finset (Fin n)) (t : Finset (Fin n)) :
    (classes J t).biUnion id = hits J t := by
  ext i
  rw [hit,not_disjoint_iff]
  constructor
  · intro m
    obtain ⟨U,u,h⟩ := mem_biUnion.mp m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    exact ⟨x,hx,(hit1 _ _ _).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,(hit1 _ _ _).mpr h⟩

lemma bucket_eq (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (z : ℝ) (h : SetFn n) :
    lump J D (ok (rows J) h) =
    effective z (numbers J D) (bucket J D (surplus J z h)) := by
  funext U
  have a := bucket_sum J D (surplus J z h) (fun C => if C.biUnion id = U then 1 else 0)
  simp only [sum_classes,mul_ite,mul_one,mul_zero] at a
  have b := one_term J D (fun _ => z) U
  rw [single_const] at b
  change nominal (numbers J D) z U = _ at b
  rw [effective,a,b,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : hits J t = U
  · by_cases ht : t.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp ht
      have c : clean (rows J) {x} := by simp [clean]
      simp [surplus,ok,c,e]
    simp [surplus,ht,e]
  simp [e]

lemma surplus_nonneg (J : Fin m → Finset (Fin n)) (pos : ∀ t, 0 ≤ h t)
    (ge : ∀ x, z ≤ h {x}) (t) : 0 ≤ surplus J z h t := by
  by_cases ht : t.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp ht
    have c : clean (rows J) {x} := by simp [clean]
    simpa [surplus,ok,c] using ge x
  simp only [surplus,if_neg ht,sub_zero,ok]
  split <;> first | exact le_rfl | exact pos _

lemma surplus_clean {t} (e : surplus J z h t ≠ 0) : clean (rows J) t := by
  by_cases ht : t.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp ht
    simp [clean]
  by_contra c
  exact e (by simp [surplus,ok,ht,c])

lemma cut_letter (O D : Finset (Fin n)) (f : SetFn n) (sub : O ⊆ D) :
    (∑ t ∈ D.powerset, if (t ∩ O).card = 1 then f t else 0) =
    ∑ x ∈ O, ∑ s ∈ (D \ O).powerset, f (insert x s) := by
  rw [← sum_filter,← sum_product']
  symm
  refine sum_bij (fun a _ => insert a.1 a.2) ?_ ?_ ?_ ?_
  · rintro ⟨x,s⟩ hs
    obtain ⟨hx,h⟩ := mem_product.mp hs
    have ds : s ⊆ D \ O := mem_powerset.mp h
    have e : insert x s ∩ O = {x} := by
      ext y
      simp only [mem_inter,mem_insert,mem_singleton]
      have a (hy : y ∈ s) := (mem_sdiff.mp (ds hy)).2
      grind
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (sub hx) (ds.trans sdiff_subset)),
      by simpa [e]⟩
  · rintro ⟨x,s⟩ hs ⟨y,u⟩ hu e
    simp only [mem_product,mem_powerset,subset_iff,mem_sdiff] at hs hu
    have xy : x = y := by
      have a : x ∈ insert y u := e ▸ mem_insert_self x s
      grind
    subst y
    have eq : s = u := by
      ext a
      have g : a ∈ insert x s ↔ a ∈ insert x u := by rw [e]
      simp only [mem_insert] at g
      grind
    rw [eq]
  · intro t ht
    obtain ⟨hd,card⟩ := mem_filter.mp ht
    obtain ⟨x,eq⟩ := card_eq_one.mp card
    have a : x ∈ t ∧ x ∈ O := mem_inter.mp (by rw [eq]; simp)
    refine ⟨(x,t.erase x),mem_product.mpr ⟨a.2,mem_powerset.mpr ?_⟩,insert_erase a.1⟩
    intro i hi
    have ih := mem_erase.mp hi
    refine mem_sdiff.mpr ⟨mem_powerset.mp hd ih.2,fun h => ih.1 ?_⟩
    exact mem_singleton.mp (eq ▸ mem_inter.mpr ⟨ih.2,h⟩)
  · exact fun _ _ => rfl

lemma classify_cut (touch : touchAll J D) {t : Finset (Fin n)}
    (sub : t ⊆ D) (c : clean (rows J) t) (B : Family m) :
    (classes J t ∩ B).card =
    (t ∩ D.filter fun x => hits J {x} ∈ B).card := by
  let O := D.filter fun x => hits J {x} ∈ B
  have e : classes J t ∩ B = classes J (t ∩ O) := by
    ext U
    simp only [classes,mem_inter,mem_image,O,mem_filter]
    have st := Finset.subset_iff.mp sub
    grind
  rw [e]
  apply classes_card touch (inter_subset_left.trans sub)
  exact fun x hx y hy => c x (mem_inter.mp hx).1 y (mem_inter.mp hy).1

lemma one_fee (zz : z < 1) (pos : ∀ t, 0 ≤ h t)
    (x : Fin n) (s : Finset (Fin n)) (hx : x ∉ s) :
    fee z (surplus J z h) (insert x s) ≤
    h (insert x s) / (1-z)^s.card - (if s = ∅ then z else 0) := by
  by_cases e : s = ∅
  · subst s
    have c : clean (rows J) {x} := by simp [clean]
    simp [fee,surplus,ok,c]
  have nc : s.card ≠ 0 := by simpa
  simp only [fee,surplus,card_insert_of_notMem hx,Nat.add_sub_cancel,
    Nat.add_right_cancel_iff, Nat.add_eq_right, nc,↓reduceIte,e,sub_zero]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold ok
  split <;> first | exact le_rfl | exact pos _

lemma projected_cuts (zz : z < 1) (touch : touchAll J D) (di : Disjoint G D)
    (pos : ∀ t, 0 ≤ h t) (ge : ∀ x, z ≤ h {x})
    (bound : ∀ A O, Disjoint G A → Disjoint O (G ∪ A) →
        ∑ x ∈ O, ∑ t ∈ A.powerset, h (insert x t) / (1-z)^t.card ≤ (O.card:ℝ)*z + E) :
    cuts z E (numbers J D) (bucket J D (surplus J z h)) := by
  refine ⟨?_,?_,?_⟩
  · intro C
    refine sum_nonneg fun t _ => ?_
    split <;> first | exact le_rfl | exact surplus_nonneg J pos ge _
  · intro C ne
    by_contra bad
    apply ne
    apply sum_eq_zero
    intro t ht
    split
    next e =>
      by_contra b
      exact bad (e ▸ good_classes touch (mem_powerset.mp ht) (surplus_clean b))
    rfl
  intro B
  let O := D.filter fun x => hits J {x} ∈ B
  let u := surplus J z h
  have bt := bucket_sum J D u (fun C =>
    if (C ∩ B).card = 1 then (1:ℝ) / (1-z)^(C.card-1) else 0)
  simp only [mul_ite,mul_zero,← mul_div_assoc,mul_one] at bt
  rw [bt]
  have eq : (∑ t ∈ D.powerset, if (classes J t ∩ B).card = 1 then
      u t / (1-z)^((classes J t).card-1) else 0) =
      ∑ t ∈ D.powerset, if (t ∩ O).card = 1 then fee z u t else 0 := by
    refine sum_congr rfl fun t ht => ?_
    by_cases b : u t = 0
    · simp [fee,b]
    have c := surplus_clean b
    rw [classify_cut touch (mem_powerset.mp ht) c,classes_card touch (mem_powerset.mp ht) c]
    rfl
  rw [eq,cut_letter O D _ (filter_subset ..)]
  have dd : Disjoint O (G ∪ (D \ O)) := disjoint_union_right.mpr
    ⟨di.symm.mono_left (filter_subset ..),disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2⟩
  have e := bound (D \ O) O (di.mono_right sdiff_subset) dd
  refine le_trans (b := ∑ x ∈ O, ∑ s ∈ (D \ O).powerset,
     (h (insert x s) / (1-z)^s.card - (if s = ∅ then z else 0))) ?_ ?_
  · exact sum_le_sum fun x hx => sum_le_sum fun s hs =>
      one_fee zz pos x s fun a => (mem_sdiff.mp (mem_powerset.mp hs a)).2 hx
  · simp only [sum_sub_distrib,sum_ite_eq',mem_powerset,empty_subset,↓reduceIte,
      sum_const,nsmul_eq_mul]
    linarith only [e]

variable {F : Finset (Finset (Fin n))} {W V : SetFn n}

lemma safe_of_query (r : Rec F z W) (cap : L+z < 1)
    (testQ : ∀ A Q : Finset (Fin n), Disjoint A Q →
       z * ∑ x ∈ Q, W (A \ N F x) ≤ (L + (Q.card:ℝ)*z) * W A) :
    ∀ A, 0 < W A ∧ charge F W z A (univ \ A) ≤ L := by
  have pos (A) : 0 < W A := by
    induction A using Finset.induction_on with
    | empty => rw [r.1]; exact one_pos
    | @insert x A hx ih =>
      have m := testQ A {x} (by simpa)
      simp only [sum_singleton,card_singleton,Nat.cast_one,one_mul] at m
      rw [r.2 A x hx]
      exact sub_pos.mpr (lt_of_le_of_lt m (mul_lt_of_lt_one_left ih cap))
  intro A
  have m := testQ A (univ \ A) (disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx)
  refine ⟨pos A,?_⟩
  rw [ColoringProjection.charge,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  simp only [ratio,← sum_div,mul_sub,← mul_div_assoc]
  rw [sub_le_iff_le_add,div_le_iff₀ (pos A)]
  linarith only [m]

lemma query_value {A Q : Finset (Fin n)} (r : Rec F z W) (p : Rec (insert Q F) z V)
    (d : Disjoint A Q) :
    V A = W A ∧ V (A ∪ Q) = W A - z * ∑ x ∈ Q, W (A \ N F x) := by
  have agree {B} (sub : B ⊆ A) : V B = W B := by
    have p' : Rec (F ∪ {Q}) z V := by simpa using p
    refine stay r p' fun x hx R hr => ?_
    rw [mem_singleton.mp hr]
    exact disjoint_left.mp d (sub hx)
  have er : V (A ∪ Q) = V ((A ∪ Q) \ Q) -
      z * ∑ x ∈ (A ∪ Q) ∩ Q, V ((A ∪ Q) \ N (insert Q F) x) :=
    coloring_profile_row_recurrence (F := insert Q F) p.2 _ _ (mem_insert_self _ _)
  have e1 : (A ∪ Q) \ Q = A := by
    ext x
    simp only [mem_sdiff,mem_union]
    have : x ∈ A → x ∉ Q := fun h => disjoint_left.mp d h
    tauto
  have e2 : (A ∪ Q) ∩ Q = Q := by ext; simp
  rw [e1,e2,agree Subset.rfl] at er
  refine ⟨agree Subset.rfl,er.trans ?_⟩
  congr 2
  refine sum_congr rfl fun x hx => ?_
  have e : (A ∪ Q) \ N (insert Q F) x = A \ N F x := by
    have hq : N (insert Q F) x = Q ∪ N F x := by
      ext y
      simp [N,hx,filter_insert]
    ext y
    rw [hq]
    simp only [mem_sdiff,mem_union]
    have : y ∈ A → y ∉ Q := fun h => disjoint_left.mp d h
    tauto
  rw [e,agree sdiff_subset]

lemma transfer {i : Fin m} {s : Fin m → ℝ} (zp : 0 < z) (zz : z < 1)
    (r : Rec F z W) (safe : Safe F z E) (p : Rec (F ∪ rows J) z V)
    (ht : test s i z E L) (hs : ∀ j, j ≠ i → ((J j).card:ℝ)*z ≤ s j)
    (A : Finset (Fin n)) (d : Disjoint A (J i)) :
    (1-L-((J i).card:ℝ)*z) * V A ≤ V (A ∪ J i) := by
  let D := (A ∪ J i).filter fun x => ∃ j, x ∈ J j
  let G := (A ∪ J i) \ D
  have sub : J i ⊆ D := fun x hx => mem_filter.mpr ⟨mem_union_right A hx,⟨i,hx⟩⟩
  have di : Disjoint G D := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have touch : touchAll J D := fun _ h => (mem_filter.mp h).2
  have off (x) (hx : x ∈ G) (j) : x ∉ J j :=
    fun m => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,⟨j,m⟩⟩)
  have w (U) := (safe W r U).1
  obtain ⟨h,pos,h1,cut,mat,_,_,row⟩ :=
    coloring_profile_projection_matching zp zz r safe J p G D off di touch
  have ge (x) : z ≤ h {x} := by
    rw [h1]
    exact le_mul_of_one_le_right zp.le (ratio_ge zp r w G x)
  let k := numbers J D
  have good := projected_cuts zz touch di pos ge cut
  have eq (j) : through (nominal k z) j = ((D ∩ J j).card:ℝ)*z := by
    have e : nominal k z = single J D (fun _ => z) :=
      funext fun U => (single_const J D z U).symm
    rw [e,single_through]
  have hs' (j) (hj : j ≠ i) : through (nominal k z) j ≤ s j := by
    rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le) (hs j hj)
  rw [bucket_eq J D z h] at mat
  have a := ht k _ _ good hs' mat
  have top : act J D univ = D := by ext x; simp [act]
  have full : G ∪ D = A ∪ J i := sdiff_union_of_subset (filter_subset ..)
  have small : G ∪ (D \ J i) = A := by
    ext x
    have v := @sub x
    have a' : x ∈ A → x ∉ J i := fun hx => disjoint_left.mp d hx
    have b : x ∈ G ∪ D ↔ x ∈ A ∪ J i := by rw [full]
    simp only [mem_union,mem_sdiff] at b ⊢
    grind
  rw [eq,inter_eq_right.mpr sub,act_erase,top,full,small,← mul_div_assoc] at a
  exact (div_le_div_iff_of_pos_right (w G)).mp a

def withQuery (R : Fin m → Finset (Fin n)) (Q : Finset (Fin n)) :
    Fin (m+1) → Finset (Fin n) := Fin.cons Q R

lemma withQuery_rows (R : Fin m → Finset (Fin n)) (Q : Finset (Fin n)) :
    rows (withQuery R Q) = insert Q (rows R) := by
  ext U
  simp only [rows,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => left; simp [withQuery]
    | succ i => right; exact ⟨i,by simp [withQuery]⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,by simp [withQuery]⟩
    · exact ⟨i.succ,by simp [withQuery]⟩

end
end ColoringKernel

open Finset ColoringKernel ColoringProjection in
theorem coloring_profile_projection_test {n m : ℕ} {F : Finset (Finset (Fin n))}
    {z E L : ℝ} (R : Fin m → Finset (Fin n)) (zp : 0 < z) (zz : z < 1)
    (cap : L+z < 1) (safe : Safe F z E)
    (s : Fin (m+1) → ℝ) (size : ∀ j, ((R j).card:ℝ)*z ≤ s j.succ)
    (ht : ColoringKernel.test s 0 z E L) : Safe (F ∪ rows R) z L := by
  obtain ⟨W,_,r⟩ := coloring_profile_indep_recurrence F z
  intro V v
  refine safe_of_query v cap ?_
  intro A Q d
  obtain ⟨U,_,p⟩ := coloring_profile_indep_recurrence (insert Q (F ∪ rows R)) z
  have id : F ∪ rows (withQuery R Q) = insert Q (F ∪ rows R) := by
    rw [withQuery_rows]
    ext
    simp [or_left_comm]
  have p' : Rec (F ∪ rows (withQuery R Q)) z U := id.symm ▸ (show Rec _ _ _ from p)
  have size' (j : Fin (m+1)) (hj : j ≠ 0) : (((withQuery R Q) j).card:ℝ)*z ≤ s j := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simpa [withQuery] using size j
  have h := ColoringKernel.transfer zp zz r safe p' ht size' A (by simpa [withQuery] using d)
  obtain ⟨sm,full⟩ := query_value v p d
  simp only [withQuery,Fin.cons_zero,sm,full] at h
  linarith only [h]
