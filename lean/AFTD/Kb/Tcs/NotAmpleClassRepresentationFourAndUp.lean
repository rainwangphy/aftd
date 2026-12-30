import AFTD.Prelude
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# not_ample_class_representation_four_and_up

Topic: learning   Node: 3ef32e34d8e2

Provenance: original. Related work: Refutation of the representation-map assertion in arXiv:2612.41877 Question 5.2. Theorem 4.3 covers VC dimension at most three. The projection bijections in Lemma 2.2(a) and the nested extension idea in arXiv:1812.02099 Section 6.4 motivate the proof. The separate compression question remains open.

The following universal assertion is false. For every finite type X in Type 0 with decidable equality and every finite set C of Boolean functions X → Bool, if C is ample and C shatters some finite subset of X of cardinality at least four, then there is a function r assigning a Boolean function on X to each finite subset S of X such that both conditions hold. First, for each S shattered by C, r(S) belongs to C and every Boolean function agreeing with r(S) at every coordinate outside S belongs to C. Second, for any two distinct shattered sets S and T there is a coordinate in their union where r(S) and r(T) differ. The negation is of the whole universal statement.
-/

namespace AmpleBlock
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev W (X : Type*) := X → Bool
def lab (F : Finset (W X)) : Finset (Finset X) := univ.filter (concept_class_shatters F)
@[simp] lemma mem_lab {F : Finset (W X)} {S : Finset X} : S ∈ lab F ↔ concept_class_shatters F S := by simp [lab]
def matchAt (Y : Finset X) (v w : W X) : Prop := ∀ i ∈ Y, v i = w i
def covers (F : Finset (W X)) (L : W X → Finset X) : Prop :=
  ∀ v ∈ F, ∀ Y : Finset X, ∃! w : W X, w ∈ F ∧ L w ⊆ Y ∧ matchAt Y w v
def legal (F : Finset (W X)) (L : W X → Finset X) : Prop :=
  ∀ v ∈ F, ∀ w : W X, (∀ i, i ∉ L v → w i = v i) → w ∈ F
def relrep (F D : Finset (W X)) : Prop :=
  ∃ r : Finset X → W X,
    (∀ S ∈ lab F \ lab D, r S ∈ F ∧
      (∀ w : W X, (∀ i, i ∉ S → w i = r S i) → w ∈ F) ∧
      ∀ w ∈ D, ∃ i ∈ S, r S i ≠ w i) ∧
    ∀ S ∈ lab F \ lab D, ∀ T ∈ lab F \ lab D, S ≠ T →
      ∃ i ∈ S ∪ T, r S i ≠ r T i

variable {F D : Finset (W X)}

private lemma bool_ext_true {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

lemma pajor_proj (F : Finset (W X)) (Y : Finset X) :
    (F.image fun v => fun i : Y => v i.val).card ≤ ((lab F).filter (· ⊆ Y)).card := by
  let A : Finset (Finset X) := F.image fun v => Y.filter fun x => v x = true
  let readOn : Finset X → (Y → Bool) := fun t i => decide (i.val ∈ t)
  have hproj : (F.image fun v => fun i : Y => v i.val) ⊆ A.image readOn := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨Y.filter (fun x => v x = true), mem_image.mpr ⟨v,hv,rfl⟩, ?_⟩
    funext i
    apply bool_ext_true
    simp [readOn, i.property]
  have hsh : A.shatterer ⊆ (lab F).filter (· ⊆ Y) := by
    intro S hs
    have h := mem_shatterer.mp hs
    obtain ⟨t,ht,hst⟩ := h.exists_superset
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    have hsy : S ⊆ Y := hst.trans (filter_subset _ _)
    refine mem_filter.mpr ⟨mem_lab.mpr ?_,hsy⟩
    intro f
    let R := S.filter fun x => ∃ hx : x ∈ S, f ⟨x,hx⟩ = true
    obtain ⟨u,hu,he⟩ := h (show R ⊆ S from filter_subset _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    refine ⟨v,hv,?_⟩
    intro i
    have hi : i.val ∈ S ∩ Y.filter (fun x => v x = true) ↔ i.val ∈ R := by rw [he]
    simp only [R,mem_inter,mem_filter] at hi
    apply bool_ext_true
    constructor
    · intro hvi
      obtain ⟨hx,hx'⟩ := (hi.mp ⟨i.property,hsy i.property,hvi⟩).2
      exact hx'
    · intro hfi
      exact (hi.mpr ⟨i.property, i.property, hfi⟩).2.2
  exact (card_le_card hproj).trans (card_image_le.trans
    ((card_le_card_shatterer A).trans (card_le_card hsh)))

lemma pajor (F : Finset (W X)) : F.card ≤ (lab F).card := by
  have hi : Function.Injective (fun v : W X => fun i : (univ : Finset X) => v i.val) := by
    intro v w hvw
    funext x
    exact congrFun hvw ⟨x,mem_univ _⟩
  have h := pajor_proj F univ
  rw [card_image_of_injective _ hi] at h
  exact h.trans (card_le_card (filter_subset _ _))

lemma lab_card (h : is_ample_class F) : (lab F).card = F.card := by
  refine Eq.trans ?_ h.2.symm
  apply congrArg Finset.card
  ext S
  simp only [mem_lab,mem_filter,mem_univ,true_and] <;> rfl

lemma ample_of_le (ne : F.Nonempty) (h : (lab F).card ≤ F.card) : is_ample_class F := by
  refine ⟨ne, Eq.trans (le_antisymm (pajor F) h) ?_⟩
  apply congrArg Finset.card
  ext S
  simp only [mem_lab,mem_filter,mem_univ,true_and] <;> rfl

lemma lab_mono (hd : D ⊆ F) : lab D ⊆ lab F := by
  intro S hs
  apply mem_lab.mpr
  intro f
  obtain ⟨v,hv,hf⟩ := mem_lab.mp hs f
  exact ⟨v,hd hv,hf⟩

lemma lab_down {S T : Finset X} (hs : S ∈ lab F) (ht : T ⊆ S) : T ∈ lab F := by
  apply mem_lab.mpr
  intro f
  let g : S → Bool := fun i => if h : i.val ∈ T then f ⟨i.val,h⟩ else false
  obtain ⟨v,hv,hf⟩ := mem_lab.mp hs g
  refine ⟨v,hv,?_⟩
  intro i
  have hx := hf ⟨i.val,ht i.property⟩
  simpa [g,i.property] using hx

lemma legal_lab {L : W X → Finset X} (hl : legal F L) {v : W X} (hv : v ∈ F) :
    L v ∈ lab F := by
  apply mem_lab.mpr
  intro f
  let w : W X := fun i => if h : i ∈ L v then f ⟨i,h⟩ else v i
  refine ⟨w,hl v hv w ?_,?_⟩
  · intro i hi
    simp [w, hi]
  · intro i
    simp [w, i.property]


lemma fiber_inj {L : W X → Finset X} (hc : covers F L)
    {Y : Finset X} {v w : W X} (hv : v ∈ F) (hw : w ∈ F)
    (sv : L v ⊆ Y) (sw : L w ⊆ Y) (he : matchAt Y v w) : v = w :=
  (hc w hw Y).unique ⟨hv, sv, he⟩ ⟨hw, sw, fun _ _ => rfl⟩

lemma fiber_count_subsets {L : W X → Finset X} (hc : covers F L)
    {Y : Finset X} (hy : Y ∈ lab F) :
    (F.filter fun v => L v ⊆ Y).card = Y.powerset.card := by
  have hs : concept_class_shatters F Y := mem_lab.mp hy
  have hcard : Y.powerset.card = (univ : Finset (Y → Bool)).card := by
    simp [Fintype.card_fun]
  rw [hcard]
  refine Finset.card_bij (fun v _ => fun i : Y => v i.val)
    (fun _ _ => mem_univ _) ?_ ?_
  · intro v hv w hw he
    obtain ⟨hvF, sv⟩ := mem_filter.mp hv
    obtain ⟨hwF, sw⟩ := mem_filter.mp hw
    exact fiber_inj hc hvF hwF sv sw (fun i hi => congrFun he ⟨i, hi⟩)
  · intro p _
    obtain ⟨w, hw, hp⟩ := hs p
    obtain ⟨v, ⟨hv, sv, he⟩, _⟩ := hc w hw Y
    refine ⟨v, mem_filter.mpr ⟨hv, sv⟩, ?_⟩
    funext i
    exact (he i.val i.property).trans (hp i)

lemma fiber_count_exact {L : W X → Finset X} (hc : covers F L)
    {Y : Finset X} (hy : Y ∈ lab F) :
    (F.filter fun v => L v = Y).card = 1 := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    let n := fun S : Finset X => (F.filter fun v => L v = S).card
    have hsum : ∑ S ∈ Y.powerset, n S = Y.powerset.card := by
      unfold n
      rw [Finset.sum_card_fiberwise_eq_card_filter, ← fiber_count_subsets hc hy]
      apply congrArg Finset.card
      ext v
      simp only [mem_filter, mem_powerset]
    have hproper : ∑ S ∈ Y.powerset.erase Y, n S = (Y.powerset.erase Y).card := by
      have h : ∀ S ∈ Y.powerset.erase Y, n S = 1 := by
        intro S hs
        obtain ⟨hne, hm⟩ := mem_erase.mp hs
        have hsub : S ⊆ Y := mem_powerset.mp hm
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (lab_down hy hsub)
      simpa only [Nat.mul_one] using Finset.sum_const_nat h
    have hself : Y ∈ Y.powerset := mem_powerset.mpr Subset.rfl
    rw [← Finset.sum_erase_add Y.powerset n hself, hproper] at hsum
    exact Nat.add_left_cancel (hsum.trans (Finset.card_erase_add_one hself).symm)

lemma fiber_exact {L : W X → Finset X} (hc : covers F L)
    {Y : Finset X} (hy : Y ∈ lab F) :
    ∃! v : W X, v ∈ F ∧ L v = Y := by
  simpa only [mem_filter] using
    (Finset.card_eq_one_iff_existsUnique.mp (fiber_count_exact hc hy))

lemma fiber_small_cover (hD : is_ample_class D) (hd : D ⊆ F)
    {L : W X → Finset X} (hc : covers F L) (good : ∀ v ∈ D, L v ∈ lab D)
    (Y : Finset X) (w : W X) (hw : w ∈ D) :
    ∃ v ∈ D, L v ⊆ Y ∧ matchAt Y v w := by
  have hinj : Set.InjOn L (↑D : Set (W X)) := by
    intro a ha b hb he
    exact (fiber_exact hc (lab_mono hd (good a ha))).unique
      ⟨hd ha, rfl⟩ ⟨hd hb, he.symm⟩
  have him : D.image L = lab D := by
    apply Finset.eq_of_subset_of_card_le
    · intro S hs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      exact good a ha
    · exact le_of_eq ((lab_card hD).trans (Finset.card_image_of_injOn hinj).symm)
  let A := D.filter fun v => L v ⊆ Y
  let p := fun v : W X => fun i : Y => v i.val
  have sub : A ⊆ D := filter_subset _ _
  have hlabels : (lab D).filter (· ⊆ Y) ⊆ A.image L := by
    intro S hs
    obtain ⟨hs, hsub⟩ := mem_filter.mp hs
    rw [← him] at hs
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hsub⟩, rfl⟩
  have hpinj : Set.InjOn p (↑A : Set (W X)) := by
    intro a ha b hb he
    exact fiber_inj hc (hd (sub ha)) (hd (sub hb))
      (Y := Y) (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (fun i hi => congrFun he ⟨i, hi⟩)
  have hp : A.image p = D.image p := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_image sub)
    calc
      (D.image p).card ≤ ((lab D).filter (· ⊆ Y)).card := pajor_proj D Y
      _ ≤ (A.image L).card := Finset.card_le_card hlabels
      _ ≤ A.card := Finset.card_image_le
      _ = (A.image p).card := (Finset.card_image_of_injOn hpinj).symm
  have hm : p w ∈ A.image p := by
    rw [hp]
    exact mem_image_of_mem p hw
  obtain ⟨v, hv, he⟩ := mem_image.mp hm
  exact ⟨v, sub hv, (mem_filter.mp hv).2, fun i hi => congrFun he ⟨i, hi⟩⟩

lemma relative_of_good (hF : is_ample_class F) (hD : is_ample_class D)
    (hd : D ⊆ F) {L : W X → Finset X} (hl : legal F L) (hc : covers F L)
    (good : ∀ v ∈ D, L v ∈ lab D) : relrep F D := by
  have hex : ∀ S : Finset X, ∃ v : W X, S ∈ lab F → v ∈ F ∧ L v = S := by
    intro S
    by_cases hs : S ∈ lab F
    · obtain ⟨v, hv⟩ := (fiber_exact hc hs).exists
      exact ⟨v, fun _ => hv⟩
    · obtain ⟨v, _⟩ := hF.1
      exact ⟨v, fun h => (hs h).elim⟩
  choose r hr using hex
  refine ⟨r, ?_, ?_⟩
  · intro S hs
    obtain ⟨hsF, hsD⟩ := mem_sdiff.mp hs
    obtain ⟨hv, he⟩ := hr S hsF
    refine ⟨hv, ?_, ?_⟩
    · intro w hw
      apply hl (r S) hv w
      rw [he]
      exact hw
    · intro w hw
      by_contra! heq
      obtain ⟨v, hvD, sv, hew⟩ := fiber_small_cover hD hd hc good S w hw
      have hev : r S = v := fiber_inj hc hv (hd hvD) (Y := S) he.subset sv
        (fun i hi => (heq i hi).trans (hew i hi).symm)
      apply hsD
      rw [← he, hev]
      exact good v hvD
  · intro S hs T ht hne
    obtain ⟨hv, ev⟩ := hr S (mem_sdiff.mp hs).1
    obtain ⟨hw, ew⟩ := hr T (mem_sdiff.mp ht).1
    by_contra! heq
    have hev : r S = r T := fiber_inj hc hv hw (Y := S ∪ T)
      (by rw [ev]; exact subset_union_left)
      (by rw [ew]; exact subset_union_right) heq
    exact hne (ev.symm.trans ((congrArg L hev).trans ew))

def Represents (F : Finset (W X)) (r : Finset X → W X) : Prop :=
  (∀ S, concept_class_shatters F S → r S ∈ F ∧
    ∀ v : X → Bool, (∀ x, x ∉ S → v x = r S x) → v ∈ F) ∧
  (∀ S T, concept_class_shatters F S → concept_class_shatters F T → S ≠ T →
    ∃ x ∈ S ∪ T, r S x ≠ r T x)

lemma invert (hF : is_ample_class F) {r : Finset X → W X} (hr : Represents F r) :
    ∃ L, legal F L ∧ covers F L := by
  have sub : (lab F).image r ⊆ F := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    exact (hr.1 s (mem_lab.mp hs)).1
  have inj (Y : Finset X) : Set.InjOn (fun s => fun i : Y => r s i.val)
      (↑((lab F).filter (· ⊆ Y)) : Set (Finset X)) := by
    intro s hs t ht e
    obtain ⟨hs,sy⟩ := mem_filter.mp hs
    obtain ⟨ht,ty⟩ := mem_filter.mp ht
    by_contra ne
    obtain ⟨i,hi,d⟩ := hr.2 s t (mem_lab.mp hs) (mem_lab.mp ht) ne
    exact d (congrFun e ⟨i,union_subset sy ty hi⟩)
  have ir : Set.InjOn r (↑(lab F) : Set (Finset X)) := by
    intro s hs t ht e
    by_contra ne
    obtain ⟨i,_,d⟩ := hr.2 s t (mem_lab.mp hs) (mem_lab.mp ht) ne
    exact d (congrFun e i)
  have im : (lab F).image r = F := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn ir, lab_card hF]
  have pick : ∀ v : W X, ∃ S, v ∈ F → S ∈ lab F ∧ r S = v := by
    intro v
    by_cases hv : v ∈ F
    · rw [← im] at hv
      obtain ⟨S,hs,e⟩ := mem_image.mp hv
      exact ⟨S,fun _ => ⟨hs,e⟩⟩
    exact ⟨∅,fun h => (hv h).elim⟩
  choose L hL using pick
  refine ⟨L,?_,?_⟩
  · intro v hv w hw
    obtain ⟨hs,e⟩ := hL v hv
    apply (hr.1 _ (mem_lab.mp hs)).2
    rwa [e]
  intro v hv Y
  let p : W X → (Y → Bool) := fun w i => w i.val
  let U := (lab F).filter (· ⊆ Y)
  have ip : U.image (fun s => p (r s)) = F.image p := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (hr.1 S (mem_lab.mp (mem_filter.mp hs).1)).1
    rw [card_image_of_injOn (show Set.InjOn (fun s => p (r s)) (↑U : Set (Finset X)) from inj Y)]
    exact pajor_proj _ _
  have hv' : p v ∈ U.image (fun s => p (r s)) := ip.symm ▸ mem_image_of_mem p hv
  obtain ⟨S,hS,he⟩ := mem_image.mp hv'
  have hs := (mem_filter.mp hS).1
  have hsF := (hr.1 S (mem_lab.mp hs)).1
  have es := ir (hL _ hsF).1 hs (hL _ hsF).2
  refine ⟨r S,⟨hsF,es.symm ▸ (mem_filter.mp hS).2,fun i hi => congrFun he ⟨i,hi⟩⟩,?_⟩
  rintro w ⟨hw,hy,hm⟩
  obtain ⟨hl,e⟩ := hL w hw
  have hwS : L w = S := by
    apply inj Y (mem_filter.mpr ⟨hl,hy⟩) hS
    funext i
    change r (L w) i.val = r S i.val
    rw [e]
    exact (hm _ i.property).trans (congrFun he i).symm
  rw [← hwS,e]



variable {J : Type} [Fintype J] [DecidableEq J]
def row (v : W (J × X)) (i : J) : W X := fun x => v (i,x)
def part (S : Finset (J × X)) (i : J) : Finset X := univ.filter (fun x => (i,x) ∈ S)
@[simp] lemma mem_part {S : Finset (J × X)} {i : J} {x : X} :
    x ∈ part S i ↔ (i,x) ∈ S := by simp [part]
def pool (J : Type) [Fintype J] [DecidableEq J] (F D : Finset (W X)) : Finset (W (J × X)) :=
  univ.filter fun v => (∀ i, row v i ∈ F) ∧ ∀ i j, row v i ∉ D → row v j ∉ D → i = j
lemma mem_pool {v : W (J × X)} :
    v ∈ pool J F D ↔ (∀ i, row v i ∈ F) ∧ ∀ i j, row v i ∉ D → row v j ∉ D → i = j := by
  simp only [pool,mem_filter,mem_univ,true_and]

private lemma nested_code {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset α) (F D : Finset β)
    (hB : B ⊆ A) (hD : D ⊆ F) (hAF : A.card = F.card) (hBD : B.card = D.card)
    (b₀ : β) :
    ∃ c : α → β, (∀ a ∈ A, c a ∈ F) ∧ (∀ a ∈ B, c a ∈ D) ∧
      ∀ a ∈ A, ∀ a' ∈ A, c a = c a' → a = a' := by
  let e : B ≃ D := Finset.equivOfCardEq hBD
  let f : ↥(A \ B) ≃ ↥(F \ D) := Finset.equivOfCardEq (by
    rw [card_sdiff_of_subset hB, card_sdiff_of_subset hD, hAF, hBD])
  let c : α → β := fun a =>
    if h : a ∈ B then (e ⟨a, h⟩).val
    else if k : a ∈ A \ B then (f ⟨a, k⟩).val else b₀
  have hin (a : α) (ha : a ∈ B) : c a = (e ⟨a, ha⟩).val := by
    dsimp only [c]
    rw [dif_pos ha]
  have hout (a : α) (ha : a ∈ A \ B) : c a = (f ⟨a, ha⟩).val := by
    dsimp only [c]
    rw [dif_neg (mem_sdiff.mp ha).2, dif_pos ha]
  have hd (a : α) (ha : a ∈ B) : c a ∈ D := by
    rw [hin a ha]
    exact (e ⟨a, ha⟩).property
  have hr (a : α) (ha : a ∈ A \ B) : c a ∈ F \ D := by
    rw [hout a ha]
    exact (f ⟨a, ha⟩).property
  refine ⟨c, ?_, hd, ?_⟩
  · intro a ha
    by_cases h : a ∈ B
    · exact hD (hd a h)
    exact (mem_sdiff.mp (hr a (mem_sdiff.mpr ⟨ha,h⟩))).1
  intro a ha a' ha' h
  by_cases hb : a ∈ B
  · by_cases hb' : a' ∈ B
    · rw [hin a hb, hin a' hb'] at h
      have hv : e ⟨a,hb⟩ = e ⟨a',hb'⟩ := Subtype.ext h
      exact congrArg Subtype.val (e.injective hv)
    have hx := (mem_sdiff.mp (hr a' (mem_sdiff.mpr ⟨ha',hb'⟩))).2
    exact False.elim (hx (h ▸ hd a hb))
  have hh : a ∈ A \ B := mem_sdiff.mpr ⟨ha,hb⟩
  by_cases hb' : a' ∈ B
  · exact False.elim ((mem_sdiff.mp (hr a hh)).2 (h.symm ▸ hd a' hb'))
  rw [hout a hh, hout a' (mem_sdiff.mpr ⟨ha',hb'⟩)] at h
  have hh' : a' ∈ A \ B := mem_sdiff.mpr ⟨ha',hb'⟩
  have hv : f ⟨a,hh⟩ = f ⟨a',hh'⟩ := Subtype.ext h
  exact congrArg Subtype.val (f.injective hv)

lemma pool_parts {S : Finset (J × X)} (hs : S ∈ lab (pool J F D)) :
    (∀ i, part S i ∈ lab F) ∧ ∀ i j, part S i ∉ lab D → part S j ∉ lab D → i = j := by
  have realize (p : ∀ i : J, ↥(part S i) → Bool) :
      ∃ v ∈ pool J F D, ∀ i : J, ∀ x : part S i, row v i x.val = p i x := by
    obtain ⟨v,hv,he⟩ := mem_lab.mp hs
      (fun y => p y.val.1 ⟨y.val.2, mem_part.mpr y.property⟩)
    refine ⟨v,hv,fun i x => ?_⟩
    exact he ⟨(i,x.val),mem_part.mp x.property⟩
  constructor
  · intro i
    apply mem_lab.mpr
    intro f
    let p : ∀ k : J, ↥(part S k) → Bool :=
      Function.update (β := fun k : J => ↥(part S k) → Bool) (fun _ => fun _ => false) i f
    obtain ⟨v,hv,he⟩ := realize p
    refine ⟨row v i, (mem_pool.mp hv).1 i, fun x => ?_⟩
    simpa only [p,Function.update_self] using he i x
  intro i j hi hj
  by_contra hij
  have bad (k : J) (hk : part S k ∉ lab D) :
      ∃ f : ↥(part S k) → Bool, ¬ ∃ w ∈ D, ∀ x : part S k, w x.val = f x := by
    apply not_forall.mp
    exact fun h => hk (mem_lab.mpr h)
  obtain ⟨fi,ni⟩ := bad i hi
  obtain ⟨fj,nj⟩ := bad j hj
  let p : ∀ k : J, ↥(part S k) → Bool :=
    Function.update (β := fun k : J => ↥(part S k) → Bool)
      (Function.update (β := fun k : J => ↥(part S k) → Bool) (fun _ => fun _ => false) i fi) j fj
  obtain ⟨v,hv,he⟩ := realize p
  apply hij
  apply (mem_pool.mp hv).2 i j
  · intro h
    apply ni
    refine ⟨row v i, h, fun x => ?_⟩
    simpa only [p,Function.update_of_ne hij,Function.update_self] using he i x
  · intro h
    apply nj
    refine ⟨row v j, h, fun x => ?_⟩
    simpa only [p,Function.update_self] using he j x

lemma pool_ample (J : Type) [Fintype J] [DecidableEq J] (hF : is_ample_class F)
    (hD : is_ample_class D) (hd : D ⊆ F) : is_ample_class (pool J F D) := by
  obtain ⟨w,hw⟩ := hD.1
  apply ample_of_le
  · refine ⟨fun y => w y.2, mem_pool.mpr ?_⟩
    exact ⟨fun _ => hd hw, fun _ _ hn _ => False.elim (hn hw)⟩
  obtain ⟨c,hcF,hcD,hci⟩ := nested_code (lab F) (lab D) F D
    (lab_mono hd) hd (lab_card hF) (lab_card hD) w
  let encode : Finset (J × X) → W (J × X) :=
    fun S y => c (part S y.1) y.2
  apply card_le_card_of_injOn encode
  · intro S hs
    obtain ⟨h1,h2⟩ := pool_parts (F := F) (D := D) (S := S) hs
    apply mem_pool.mpr
    refine ⟨fun i => hcF _ (h1 i), ?_⟩
    intro i j hi hj
    exact h2 i j (fun h => hi (hcD _ h)) (fun h => hj (hcD _ h))
  intro S hs T ht he
  have eq (i : J) : part S i = part T i := by
    apply hci _ ((pool_parts (F := F) (D := D) (S := S) hs).1 i)
      _ ((pool_parts (F := F) (D := D) (S := T) ht).1 i)
    funext x
    exact congrFun he (i,x)
  apply Finset.ext
  rintro ⟨i,x⟩
  rw [← mem_part, ← mem_part, eq i]

lemma pool_high (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (hD : is_ample_class D)
    (hd : D ⊆ F) (h4 : ∃ S : Finset X, concept_class_shatters F S ∧ 4 ≤ S.card) :
    ∃ S : Finset (J × X), concept_class_shatters (pool J F D) S ∧ 4 ≤ S.card := by
  obtain ⟨S,hs,hn⟩ := h4
  obtain ⟨d,hd'⟩ := hD.1
  let i : J := Classical.choice inferInstance
  let T := S.image (Prod.mk i)
  refine ⟨T, ?_, ?_⟩
  · intro f
    obtain ⟨v,hv,he⟩ := hs (fun x =>
      f ⟨(i,x.val), mem_image_of_mem (Prod.mk i) x.property⟩)
    let w : W (J × X) := fun y => if y.1 = i then v y.2 else d y.2
    have inside (j : J) (hj : j ≠ i) : row w j ∈ D := by
      have hh : row w j = d := by
        funext x
        simp [row,w,hj]
      rwa [hh]
    refine ⟨w,mem_pool.mpr ?_,?_⟩
    · constructor
      · intro j
        by_cases hj : j = i
        · subst j
          have hw : row w i = v := by
            funext x
            simp [row,w]
          rwa [hw]
        exact hd (inside j hj)
      · intro j k hj hk
        have a : j = i := Classical.byContradiction fun h => hj (inside j h)
        have b : k = i := Classical.byContradiction fun h => hk (inside k h)
        exact a.trans b.symm
    · rintro ⟨⟨j,x⟩,hx⟩
      obtain ⟨y,hy,heq⟩ := mem_image.mp hx
      have ej := (Prod.mk.inj heq).1
      have ex := (Prod.mk.inj heq).2
      subst j
      subst x
      simpa [w] using he ⟨y,hy⟩
  · have inj : Function.Injective (Prod.mk i : X → J × X) :=
      fun _ _ h => (Prod.mk.inj h).2
    rw [show T.card = S.card from card_image_of_injective S inj]
    exact hn

def put (a : J → D) (j : J) (v : W X) : W (J × X) :=
  fun y => if y.1 = j then v y.2 else (a y.1).val y.2

@[simp] lemma row_put (a : J → D) (j : J) (v : W X) :
    row (put a j v) j = v := by
  funext x
  simp [row,put]

lemma row_put_ne (a : J → D) {j k : J} (h : k ≠ j) (v : W X) :
    row (put a j v) k = (a k).val := by
  funext x
  simp [row,put,h]

lemma put_mem (hd : D ⊆ F) (a : J → D) (j : J) {v : W X} (hv : v ∈ F) :
    put a j v ∈ pool J F D := by
  apply mem_pool.mpr
  have other (i : J) (ne : i ≠ j) : row (put a j v) i ∈ D := by
    rw [row_put_ne a ne]; exact (a i).property
  refine ⟨fun i => ?_,?_⟩
  · by_cases e : i = j
    · subst i; rwa [row_put]
    exact hd (other i e)
  intro i k hi hk
  have ei : i = j := by by_contra h; exact hi (other i h)
  have ek : k = j := by by_contra h; exact hk (other k h)
  exact ei.trans ek.symm

lemma slice_label (hd : D ⊆ F) {L : W (J × X) → Finset (J × X)}
    (hl : legal (pool J F D) L) (hc : covers (pool J F D) L) (a : J → D) (j : J) :
    legal F (fun v => part (L (put a j v)) j) ∧
    covers F (fun v => part (L (put a j v)) j) := by
  constructor
  · intro v hv w hw
    have h : put a j w ∈ pool J F D := by
      apply hl _ (put_mem hd a j hv)
      rintro ⟨i,x⟩ hix
      by_cases e : i = j
      · subst i
        have hx := hw x (fun h => hix (mem_part.mp h))
        simpa only [put,if_true] using hx
      simp [put,e]
    simpa only [row_put] using (mem_pool.mp h).1 j
  intro v hv Y
  let Z : Finset (J × X) := univ.filter fun y => y.1 ≠ j ∨ y.2 ∈ Y
  have mem (i : J) (x : X) : (i,x) ∈ Z ↔ i ≠ j ∨ x ∈ Y := by simp [Z]
  obtain ⟨u,⟨hu,sz,huv⟩,unique⟩ := hc _ (put_mem hd a j hv) Z
  have eu : put a j (row u j) = u := by
    funext ⟨i,x⟩
    by_cases e : i = j
    · subst i; simp [row,put]
    have he := huv (i,x) ((mem i x).mpr (.inl e))
    simpa only [put, if_neg e] using he.symm
  refine ⟨row u j,⟨(mem_pool.mp hu).1 j,?_,?_⟩,?_⟩
  · change part (L (put a j (row u j))) j ⊆ Y
    rw [eu]
    intro x hx
    exact ((mem _ _).mp (sz (mem_part.mp hx))).resolve_left (not_not.mpr rfl)
  · intro x hx
    have hh := huv (j,x) ((mem _ _).mpr (.inr hx))
    simpa only [row,put, if_true] using hh
  · rintro w ⟨hw,sw,hwv⟩
    have he : put a j w = u := by
      apply unique
      refine ⟨put_mem hd a j hw,?_,?_⟩
      · rintro ⟨i,x⟩ hx
        apply (mem i x).mpr
        by_cases e : i = j
        · subst i; exact .inr (sw (mem_part.mpr hx))
        exact .inl e
      · rintro ⟨i,x⟩ hx
        by_cases e : i = j
        · subst i
          have hh := hwv x (((mem _ _).mp hx).resolve_left (not_not.mpr rfl))
          simpa only [put, if_true] using hh
        simp [put,e]
    rw [← he,row_put]



lemma no_pool_map (hF : is_ample_class F) (hD : is_ample_class D) (hd : D ⊆ F)
    (no : ¬ relrep F D) (large : D.card < Fintype.card J)
    {r : Finset (J × X) → W (J × X)} (hr : Represents (pool J F D) r) : False := by
  obtain ⟨L,hl,hc⟩ := invert (pool_ample J hF hD hd) hr
  have bad : ∀ j : J, ∀ a : J → D, ∃ u : D, part (L (put a j u.val)) j ∉ lab D := by
    intro j a
    obtain ⟨la,ca⟩ := slice_label hd hl hc a j
    by_contra! ok
    apply no
    exact relative_of_good hF hD hd la ca (fun v hv => ok ⟨v,hv⟩)
  choose u hu using bad
  let f : J × (J → D) → (J → D) × D := fun p =>
    (Function.update p.2 p.1 (u p.1 p.2), p.2 p.1)
  have hinj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have e : Function.update a i (u i a) = Function.update b j (u j b) := (Prod.mk.inj eq).1
    have e' : a i = b j := (Prod.mk.inj eq).2
    have ep : put a i (u i a).val = put b j (u j b).val := by
      funext ⟨k,x⟩
      have ee := congrArg (fun z : D => z.val x) (congrFun e k)
      simp only [put, Function.update_apply] at ee ⊢
      split_ifs at ee ⊢ <;> exact ee
    have hj := hu j b
    rw [← ep] at hj
    have hp := put_mem hd a i (hd (u i a).property)
    have he := (pool_parts (legal_lab hl hp)).2 i j (hu i a) hj
    subst j
    have eab : a = b := by
      funext k
      by_cases ek : k = i
      · subst k; exact e'
      simpa only [Function.update_of_ne ek] using congrFun e k
    rw [eab]
  have le := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_prod, Nat.mul_comm (Fintype.card J)] at le
  obtain ⟨x,hx⟩ := hD.1
  haveI : Nonempty (J → D) := ⟨fun _ => ⟨x,hx⟩⟩
  have lt : Fintype.card D < Fintype.card J := by simpa using large
  exact (not_lt.mpr le) (Nat.mul_lt_mul_of_pos_left lt Fintype.card_pos)

end
end AmpleBlock



namespace AmpleTen
open Finset AmpleBlock
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
abbrev I := Fin 10
def word (s : ℕ) : W I := fun i => s.testBit i.val
def supp (s : ℕ) : Finset I := univ.filter fun i => word s i = true
@[simp] lemma mem_supp {s : ℕ} {i : I} : i ∈ supp s ↔ word s i = true := by
  simp [supp]
def keys (C : ℕ) := (range 1024).filter fun i => C.testBit i = true
def family (C : ℕ) := (keys C).image word
def targets (L : ℕ) := (keys L).image supp

lemma low_inj {s t : ℕ} (hs : s < 1024) (ht : t < 1024) (h : word s = word t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · exact congrFun h ⟨i,hi⟩
  have hu : 1024 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i)
  rw [Nat.testBit_lt_two_pow (hs.trans_le hu),Nat.testBit_lt_two_pow (ht.trans_le hu)]

lemma family_card (C : ℕ) : (family C).card = (keys C).card := by
  refine card_image_of_injOn ?_
  intro s hs t ht e
  exact low_inj (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp ht).1) e

lemma supp_surj (S : Finset I) : ∃ s < 1024, supp s = S := by
  have inj : Set.InjOn supp (↑(range 1024) : Set ℕ) := by
    intro s hs t ht e
    apply low_inj (mem_range.mp hs) (mem_range.mp ht)
    funext i
    have eq : word s i = true ↔ word t i = true := by rw [← mem_supp, ← mem_supp, e]
    cases a : word s i <;> cases b : word t i <;> simp_all only [Bool.false_eq_true,iff_true,
      true_iff, not_true_eq_false, a,b]
  have equ : (range 1024).image supp = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,card_range]
    simp [I]
  have hh : S ∈ (range 1024).image supp := equ.symm ▸ mem_univ S
  simpa only [mem_image,mem_range] using hh

def ones : ℕ := 2^1024 - 1
def col : ℕ → ℕ
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0
def checkAll (p : ℕ → Bool) := (List.range 1024).all p
lemma byCheck {p : ℕ → Bool} (h : checkAll p = true) {n : ℕ} (hn : n < 1024) :
    p n = true :=
  List.all_eq_true.mp h n (List.mem_range.mpr hn)

private lemma masks_ok : checkAll (fun n =>
    (List.range 10).all fun i => (col i).testBit n == n.testBit i) = true := by
  decide +kernel

lemma col_spec {n i : ℕ} (hn : n < 1024) (hi : i < 10) :
    (col i).testBit n = n.testBit i := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (byCheck masks_ok hn) i (List.mem_range.mpr hi))

def cyl (s p : ℕ) : ℕ → ℕ
  | 0 => ones
  | k+1 => cyl s p k &&& (if s.testBit k then
      if p.testBit k then col k else ones ^^^ col k else ones)

lemma ones_spec {n : ℕ} (hn : n < 1024) : ones.testBit n = true := by
  simp [ones,Nat.testBit_two_pow_sub_one,hn]

lemma cyl_aux (s p : ℕ) {n : ℕ} (hn : n < 1024) {k : ℕ} (hk : k ≤ 10) :
    (cyl s p k).testBit n = true ↔
    ∀ i < k, s.testBit i = true → n.testBit i = p.testBit i := by
  induction k with
  | zero => simp [cyl,ones_spec hn]
  | succ k ih =>
    have hi : k < 10 := hk
    rw [cyl,Nat.testBit_and,Bool.and_eq_true,ih (by omega)]
    have step : (if s.testBit k then if p.testBit k then col k else ones ^^^ col k
        else ones).testBit n = true ↔ (s.testBit k = true → n.testBit k = p.testBit k) := by
      cases es : s.testBit k <;> cases ep : p.testBit k <;>
        simp [Nat.testBit_xor,ones_spec hn,col_spec hn hi]
    rw [step]
    constructor
    · rintro ⟨h,t⟩ i hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt|rfl
      · exact h i hlt
      exact t
    exact fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩

lemma cyl_spec (s p : ℕ) {n : ℕ} (hn : n < 1024) :
    (cyl s p 10).testBit n = true ↔ matchAt (supp s) (word n) (word p) := by
  rw [cyl_aux s p hn (le_refl _)]
  exact ⟨fun h i hi => h i i.isLt (mem_supp.mp hi),
    fun h i hi hs => h ⟨i,hi⟩ (mem_supp.mpr hs)⟩

lemma absent {C s p : ℕ} (zero : C &&& cyl s p 10 = 0)
    {v : W I} (hv : v ∈ family C) (hm : matchAt (supp s) v (word p)) : False := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨hn,b⟩ := mem_filter.mp hn
  have h : (C &&& cyl s p 10).testBit n = true := by
    rw [Nat.testBit_and, b, (cyl_spec s p (mem_range.mp hn)).mpr hm]
    rfl
  rw [zero] at h
  simp at h

def cert (C L ans : ℕ) : Bool :=
  checkAll fun s => L.testBit s || (C &&& cyl s ((ans >>> (10*s)) &&& 1023) 10 == 0)

lemma cert_lab {C L a : ℕ} (ok : cert C L a = true)
    (ct : (keys L).card = (keys C).card) :
    lab (family C) = targets L := by
  have sub : lab (family C) ⊆ targets L := by
    intro S hs
    obtain ⟨s,hb,rfl⟩ := supp_surj S
    have h := byCheck (p := fun s => L.testBit s ||
      (C &&& cyl s ((a >>> (10*s)) &&& 1023) 10 == 0)) ok hb
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_range.mpr hb,h⟩,rfl⟩
    let p := (a >>> (10*s)) &&& 1023
    obtain ⟨v,hv,hm⟩ := mem_lab.mp hs (fun i => word p i)
    exact (absent (s := s) (p := p) (beq_iff_eq.mp h) hv (fun i hi => hm ⟨i,hi⟩)).elim
  apply eq_of_subset_of_card_le sub
  exact card_image_le.trans (ct.le.trans ((family_card C).symm.le.trans (pajor _)))

lemma ample_cert {C L : ℕ} (hn : C.testBit 0 = true) (ok : lab (family C) = targets L)
    (ct : (keys L).card = (keys C).card) : is_ample_class (family C) := by
  apply ample_of_le
  · exact ⟨word 0,mem_image.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),hn⟩,rfl⟩⟩
  rw [ok, family_card, ← ct]
  exact card_image_le

lemma sub_bits {C D : ℕ} (sub : D &&& C = D) : family D ⊆ family C := by
  intro v hv
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  have e := congrArg (fun t : ℕ => t.testBit n) sub
  change (D &&& C).testBit n = D.testBit n at e
  rw [Nat.testBit_and,h,Bool.true_and] at e
  exact mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,e⟩,rfl⟩

def spread (D s : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (if d < 1024 && D.testBit d then cyl s d 10 else 0) ||| spread D s ds

lemma spread_use {s n D : ℕ} (hn : n < 1024) {ds : List ℕ}
    (h : (spread D s ds).testBit n = true) :
    ∃ w ∈ family D, matchAt (supp s) (word n) w := by
  induction ds with
  | nil => simp [spread] at h
  | cons d ds ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h|h
    · split at h
      · rename_i good
        simp at good
        exact ⟨word d,mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_range.mpr good.1,good.2⟩,rfl⟩,
          (cyl_spec s d hn).mp h⟩
      simp at h
    exact ih h

structure Pick (C D : ℕ) (r : Finset I → W I) : Prop where
  good : ∀ S ∈ lab (family C) \ lab (family D), r S ∈ family C ∧
    (∀ w : W I, (∀ i, i ∉ S → w i = r S i) → w ∈ family C) ∧
    ∀ w ∈ family D, ∃ i ∈ S, r S i ≠ w i
  clash : ∀ S ∈ lab (family C) \ lab (family D), ∀ T ∈ lab (family C) \ lab (family D),
    S ≠ T → ∃ i ∈ S ∪ T, r S i ≠ r T i

structure AtRoot (C : ℕ) (r : Finset I → W I) (s p : ℕ) : Prop where
  cub : ∀ w : W I, (∀ i, i ∉ supp s → w i = r (supp s) i) → w ∈ family C
  inside : matchAt (supp s) (r (supp s)) (word p)

variable {C D : ℕ} {r : Finset I → W I} {s p t q : ℕ}

lemma useRoot (h : Pick C D r) (good : supp s ∈ lab (family C) \ lab (family D))
    (ds : List ℕ) (certif : cyl s p 10 ||| spread D s ds = ones) : AtRoot C r s p := by
  obtain ⟨hm,hc,hd⟩ := h.good _ good
  refine ⟨hc,?_⟩
  obtain ⟨n,hn,e⟩ := mem_image.mp hm
  have hn' := mem_range.mp (mem_filter.mp hn).1
  have hb := ones_spec hn'
  rw [← certif,Nat.testBit_or,Bool.or_eq_true_iff] at hb
  rcases hb with a|a
  · rw [← e]
    exact (cyl_spec s p hn').mp a
  obtain ⟨w,hw,hmatch⟩ := spread_use hn' a
  obtain ⟨i,hi,ne⟩ := hd w hw
  exact (ne (by rw [← e]; exact hmatch _ hi)).elim

lemma bool_ne_same {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  revert h k
  cases a <;> cases b <;> cases c <;> decide

lemma row_step (hs : AtRoot C r s p) (i j : I) (a b : Bool) (u z : ℕ)
    (bad : C &&& cyl u z 10 = 0)
    (cover : ∀ k : I, word u k = true → word s k = false →
      (k = i ∧ word z k = a) ∨ (k = j ∧ word z k ≠ b))
    (first : r (supp s) i = a) : r (supp s) j = b := by
  by_contra hn
  let w : W I := fun k => if k ∈ supp s then word z k else r (supp s) k
  have hw := hs.cub w (fun k hk => if_neg hk)
  apply absent bad hw
  intro k hk
  by_cases ek : k ∈ supp s
  · exact if_pos ek
  dsimp only [w]
  rw [if_neg ek]
  have f : word s k = false := by simpa using ek
  rcases cover k (mem_supp.mp hk) f with ⟨e,g⟩|⟨e,g⟩
  · rw [g,e,first]
  · rw [e] at g ⊢
    exact bool_ne_same hn g

lemma col_step (h : Pick C D r) (hs : AtRoot C r s p) (ht : AtRoot C r t q)
    (gs : supp s ∈ lab (family C) \ lab (family D))
    (gt : supp t ∈ lab (family C) \ lab (family D))
    (i j : I) (a b : Bool) (ne : supp s ≠ supp t)
    (cover : ∀ k : I, word s k = true ∨ word t k = true →
      ((word s k = true ∧ word t k = true ∧ word p k = word q k) ∨
       (k = i ∧ word t k = true ∧ word q k = a) ∨
       (k = j ∧ word s k = true ∧ word p k ≠ b)))
    (first : r (supp s) i = a) : r (supp t) j = b := by
  by_contra hn
  obtain ⟨k,hk,neq⟩ := h.clash _ gs _ gt ne
  apply neq
  rw [mem_union,mem_supp,mem_supp] at hk
  rcases cover k hk with ⟨x,y,z⟩|⟨e,y,z⟩|⟨e,x,z⟩
  · rw [hs.inside k (mem_supp.mpr x),ht.inside k (mem_supp.mpr y),z]
  · rw [ht.inside k (mem_supp.mpr y),z,e,first]
  · rw [hs.inside k (mem_supp.mpr x),e]
    rw [e] at z
    exact bool_ne_same z hn


def big : ℕ := 0xd5f3fff3d5f30003c0a200a2d5f300a3d5ffffffd5ffc5cfc0aacfefdfffcfef5533ffb35533000300220022553300230501afa30501050300000f23050305234400cca00000000000000020000000204400eeaa0400040000000f2f070f072f5533ffbb5533010300220022553301234501efab0501050300000f2f070f072f
def bigL : ℕ := 0x100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff
def bigA : ℕ := 0x10060100c02c300c03001006010140c0300c030010060100c02c42124a8010060104410ca2281c0010060100c06c521455001006010141448214590010060100c1088222588010060118020d8260000010060100c02c320c53001006010140c4820c590010060100c02c8222588010060118020d8260000010140101406c9226590010140561424d90644000118001180209886000001180810006000000000010060100c02c320c03801006010440c0320c130018060342c02c421254001c260914410d4050400010060100c06c5216550010060111414d5054400018060350c10a025000001d06410005000000000010060100c02c320e53001006011140cd304c400018060350c02e028240001d064100080c0000000018160751406e128640005d144540084c000000001a0241000808000000041000000000000000000010060100c02c300c03001006010140c0300c030010060100c02c42124a8010060104410ca228000010060100c06c521468801006010141448214400010060100c1088222400010060100020c0000000010060100c02c320c68801006010140c4820c400010060100c02c8222400010060100020c0000000010140101406c9226400010140540024c00000000128201000208000000001000000000000000000010060100c02c320c03801006010440c0320c000018060342c02c421240001c260900010c0000000010060100c06c5216400010060100014c00000000180603400108000000001c00000000000000000010060100c02c320e40001006010000cc0000000018060340002c000000001c00000000000000000018160740006c000000005c000000000000000000180000000000000000000000000000000000000010060100c02c300c03001006010140c0300c030010060100c02c42124a8010060104410ca228000010060100c06c521458801006010141448214400010060100c1088222400010060100020c0000000010060100c02c320c58801006010140c4820c400010060100c02c8222400010060100020c0000000010140101406c9226400010140540024c00000000118201000208000000001000000000000000000010060100c02c320c03801006010440c0320c000018060342c02c421240001c260900010c0000000010060100c06c5216400010060100014c00000000180603400108000000001c00000000000000000010060100c02c320e40001006010000cc0000000018060340002c000000001c00000000000000000018160740006c000000005c0000000000000000001800000000000000000000000000000000000000100c0c0380c0380c0a8010440c0c40c0c2280000342c124a8124a828000090a22800028000000000100c1648c1648a22400010822100020800000000348222400224000000020c000000000000000000100c0e48c0e48a22400010822100020800000000348222400224000000020c000000000000000000749226400264000000024c0000000000000000020800000000000000000000000000000000000000100c0c0380c0380c000010440c0000c000000000342c124001240000000090000000000000000000100c1640016400000000100000000000000000003400000000000000000000000000000000000000100c0e4000e4000000001000000000000000000034000000000000000000000000000000000000007400000000000000000000000000000000000000000000000000000000000000000000000000000
lemma big_size : (keys big).card = 386 := by decide +kernel
lemma bigL_size : (keys bigL).card = 386 := by decide +kernel
lemma big_ok : cert big bigL bigA = true := by decide +kernel
lemma big_labels : lab (family big) = targets bigL :=
  cert_lab big_ok (bigL_size.trans big_size.symm)
lemma big_ample : is_ample_class (family big) :=
  ample_cert (by decide +kernel) big_labels (bigL_size.trans big_size.symm)

def small : ℕ := 0x400000004000000040000000543000200000000000000000000000000400000040000000400000000000000054300020000000000000000000000000040000000000000000000000000000000000002000000000000000000000000000000000543000005430000000000000553300224400040004000400000000000707040f
def smallL : ℕ := 0x100000000000000000000000000000001000000000000000100000001000101170000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f
def smallA : ℕ := 0x1004010040200802420010040100404c2008020010040100402c20080200100401004080200802001004010040200802440010040100404c40104c0010040100402c40100400100401004100401050001004010040200802420010040100404c20084a0010040100402c20080200100401004080200850001004010040200802488010040100404c8220100010040100402c8222500010040150020d0040100010060100c0200802420010060102004c2008020018060342002c200802001c20080200802008020010060100c0200802440010060104404c4010510018060344002c421250801c401050010d0240140010060100c0200802420010060102404c2008510018060342002c220a50801c200850008d0240120010060100c0200802508010060110004d0240110018060350002d024010801d0040100401024000001004010040200802420010040100404c2008020010040100402c20080200100401004080200802001004010040200802440010040100404c40104c0010040100402c40100400100401004100401064001004010040200802420010040100404c20084a0010040100402c20080200100401004080200862001004010040200802488010040100404c8220200010040100402c8222600010040160420e0080400010060100c0200802420010060102004c2008020018060342002c200802001c20080200802008020010060100c0200802440010060104404c4010640018060344002c421264001c401064010e4090400010060100c0200802420010060102404c2008620018060342002c220a62001c200862008e2088400010060100c0200802608010060120004e0280000018060360002e028240001e008040080c000000001004010040200802420010040100404c2008020010040100402c20080200100401004080200802001004010040200802440010040100404c40104c0010040100402c40100400100401004100401054001004010040200802420010040100404c20084a0010040100402c20080200100401004080200852001004010040200802488010040100404c8220100010040100402c8222500010040150420d0040400010060100c0200802420010060102004c2008020018060342002c200802001c20080200802008020010060100c0200802440010060104404c4010540018060344002c421254001c401054010d4050400010060100c0200802420010060102404c2008520018060342002c220a52001c200852008d2048400010060100c0200802508010060110004d0240000018060350002d024240001d004040040c000000001004010040200802420010040100404c2008020010040100402c20080200100401004080200802001004010040200802440010040100404c40104c0010040100402c40100400100401004100401040001004010040200802420010040100404c20084a0010040100402c20080200100401004080200840001004010040200802488010040100404c8220000010040100402c8222400010040140020c0000000010060100c0200802420010060102004c2008020018060342002c200802001c20080200802008400010060100c0200802440010060104404c4010400018060344002c421240001c401040010c0000000010060100c0200802420010060102404c2008400018060342002c220a40001c200840008c0000000010060100c0200802400010060100004c0000000018060340002c000000001c00000000000000000
lemma small_size : (keys small).card = 56 := by decide +kernel
lemma smallL_size : (keys smallL).card = 56 := by decide +kernel
lemma small_ok : cert small smallL smallA = true := by decide +kernel
lemma small_labels : lab (family small) = targets smallL :=
  cert_lab small_ok (smallL_size.trans small_size.symm)
lemma small_ample : is_ample_class (family small) :=
  ample_cert (by decide +kernel) small_labels (smallL_size.trans small_size.symm)

lemma in_diff {s : ℕ} (hs : s < 1024) (a : bigL.testBit s = true)
    (b : smallL.testBit s = false) :
    supp s ∈ lab (family big) \ lab (family small) := by
  rw [big_labels,small_labels]
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_range.mpr hs,a⟩,rfl⟩,?_⟩
  intro h
  obtain ⟨t,ht,e⟩ := mem_image.mp h
  obtain ⟨ht,bit⟩ := mem_filter.mp ht
  have eq : t = s := by
    refine low_inj (mem_range.mp ht) hs ?_
    funext i
    have p : word t i = true ↔ word s i = true := by rw [← mem_supp,← mem_supp,e]
    revert p
    cases word t i <;> cases word s i <;> decide
  rw [eq,b] at bit
  contradiction

lemma high : ∃ S : Finset I, concept_class_shatters (family big) S ∧ 4 ≤ S.card := by
  refine ⟨supp 15,mem_lab.mp (mem_sdiff.mp (in_diff (s := 15)
    (by decide) (by decide +kernel) (by decide +kernel))).1,by decide +kernel⟩

lemma nested : family small ⊆ family big := sub_bits (by decide +kernel)

lemma l7 : supp 7 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g7 (h : Pick big small r) : AtRoot big r 7 7 :=
  useRoot h l7 [152, 145, 922, 3, 1022, 917, 924] (by decide +kernel)

lemma l13 : supp 13 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g13 (h : Pick big small r) : AtRoot big r 13 13 :=
  useRoot h l13 [144, 145, 922, 25, 1022, 917, 916] (by decide +kernel)

lemma l14 : supp 14 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g14 (h : Pick big small r) : AtRoot big r 14 6 :=
  useRoot h l14 [145, 18, 922, 152, 1022, 917, 924] (by decide +kernel)

lemma l22 : supp 22 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g22 (h : Pick big small r) : AtRoot big r 22 6 :=
  useRoot h l22 [129, 106, 152, 922, 1022, 901, 924] (by decide +kernel)

lemma l41 : supp 41 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g41 (h : Pick big small r) : AtRoot big r 41 41 :=
  useRoot h l41 [916, 917, 990, 25, 1022, 244, 245] (by decide +kernel)

lemma l52 : supp 52 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g52 (h : Pick big small r) : AtRoot big r 52 36 :=
  useRoot h l52 [129, 922, 106, 250, 1022, 901, 990] (by decide +kernel)

lemma l97 : supp 97 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g97 (h : Pick big small r) : AtRoot big r 97 33 :=
  useRoot h l97 [926, 917, 990, 1022, 213, 245, 958] (by decide +kernel)

lemma l112 : supp 112 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g112 (h : Pick big small r) : AtRoot big r 112 32 :=
  useRoot h l112 [901, 926, 74, 990, 106, 1022, 958] (by decide +kernel)

lemma l133 : supp 133 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g133 (h : Pick big small r) : AtRoot big r 133 5 :=
  useRoot h l133 [794, 25, 126, 145, 917, 922, 1022] (by decide +kernel)

lemma l266 : supp 266 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g266 (h : Pick big small r) : AtRoot big r 266 258 :=
  useRoot h l266 [661, 18, 766, 668, 917, 1022, 924] (by decide +kernel)

lemma l388 : supp 388 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g388 (h : Pick big small r) : AtRoot big r 388 260 :=
  useRoot h l388 [538, 126, 666, 766, 1022, 794, 922] (by decide +kernel)

lemma l770 : supp 770 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g770 (h : Pick big small r) : AtRoot big r 770 258 :=
  useRoot h l770 [252, 254, 389, 766, 668, 1022, 924] (by decide +kernel)

lemma l896 : supp 896 ∈ lab (family big) \ lab (family small) :=
  in_diff (by decide) (by decide +kernel) (by decide +kernel)

lemma g896 (h : Pick big small r) : AtRoot big r 896 256 :=
  useRoot h l896 [126, 254, 389, 538, 766, 794, 1022] (by decide +kernel)

lemma path0 (h : Pick big small r) (e0 : r (supp 7) 3 = true) : False := by
  have e1 := row_step (g7 h) 3 4 true false 31 29 (by decide +kernel) (by decide +kernel) e0
  have e2 := col_step h (g7 h) (g22 h) l7 l22 4 0 false false (by decide +kernel) (by decide +kernel) e1
  have e3 := row_step (g22 h) 0 5 false true 55 4 (by decide +kernel) (by decide +kernel) e2
  have e4 := col_step h (g22 h) (g52 h) l22 l52 5 1 true false (by decide +kernel) (by decide +kernel) e3
  have e5 := row_step (g52 h) 1 6 false false 118 68 (by decide +kernel) (by decide +kernel) e4
  have e6 := col_step h (g52 h) (g112 h) l52 l112 6 2 false false (by decide +kernel) (by decide +kernel) e5
  have e7 := row_step (g112 h) 2 0 false true 117 48 (by decide +kernel) (by decide +kernel) e6
  have e8 := col_step h (g112 h) (g97 h) l112 l97 0 4 true true (by decide +kernel) (by decide +kernel) e7
  have e9 := row_step (g97 h) 4 3 true true 121 48 (by decide +kernel) (by decide +kernel) e8
  have e10 := col_step h (g97 h) (g41 h) l97 l41 3 6 true true (by decide +kernel) (by decide +kernel) e9
  have e11 := row_step (g41 h) 6 2 true true 109 73 (by decide +kernel) (by decide +kernel) e10
  have e12 := col_step h (g41 h) (g13 h) l41 l13 2 5 true false (by decide +kernel) (by decide +kernel) e11
  have e13 := row_step (g13 h) 5 1 false true 47 13 (by decide +kernel) (by decide +kernel) e12
  have e14 := col_step h (g13 h) (g7 h) l13 l7 1 3 true false (by decide +kernel) (by decide +kernel) e13
  rw [e0] at e14
  contradiction

lemma path1 (h : Pick big small r) (e0 : r (supp 7) 3 = false) : False := by
  have e1 := row_step (g7 h) 3 7 false false 143 130 (by decide +kernel) (by decide +kernel) e0
  have e2 := col_step h (g7 h) (g133 h) l7 l133 7 1 false false (by decide +kernel) (by decide +kernel) e1
  have e3 := row_step (g133 h) 1 8 false true 391 4 (by decide +kernel) (by decide +kernel) e2
  have e4 := col_step h (g133 h) (g388 h) l133 l388 8 0 true false (by decide +kernel) (by decide +kernel) e3
  have e5 := row_step (g388 h) 0 9 false false 901 516 (by decide +kernel) (by decide +kernel) e4
  have e6 := col_step h (g388 h) (g896 h) l388 l896 9 2 false false (by decide +kernel) (by decide +kernel) e5
  have e7 := row_step (g896 h) 2 1 false true 902 384 (by decide +kernel) (by decide +kernel) e6
  have e8 := col_step h (g896 h) (g770 h) l896 l770 1 7 true true (by decide +kernel) (by decide +kernel) e7
  have e9 := row_step (g770 h) 7 3 true false 906 392 (by decide +kernel) (by decide +kernel) e8
  have e10 := col_step h (g770 h) (g266 h) l770 l266 3 9 false true (by decide +kernel) (by decide +kernel) e9
  have e11 := row_step (g266 h) 9 2 true true 782 514 (by decide +kernel) (by decide +kernel) e10
  have e12 := col_step h (g266 h) (g14 h) l266 l14 2 8 true false (by decide +kernel) (by decide +kernel) e11
  have e13 := row_step (g14 h) 8 0 false true 271 6 (by decide +kernel) (by decide +kernel) e12
  have e14 := col_step h (g14 h) (g7 h) l14 l7 0 3 true true (by decide +kernel) (by decide +kernel) e13
  rw [e0] at e14
  contradiction


lemma impossible : ¬ relrep (family big) (family small) := by
  rintro ⟨r,g,c⟩
  have h : Pick big small r := ⟨g,c⟩
  cases e : r (supp 7) 3
  · exact path1 h e
  · exact path0 h e

end
end AmpleTen

theorem not_ample_class_representation_four_and_up :
    ¬ (∀ {X : Type} [Fintype X] [DecidableEq X],
      ∀ C : Finset (X → Bool), is_ample_class C →
      (∃ S : Finset X, concept_class_shatters C S ∧ 4 ≤ S.card) →
      ∃ r : Finset X → (X → Bool),
        (∀ S, concept_class_shatters C S → r S ∈ C ∧
          ∀ v : X → Bool, (∀ x, x ∉ S → v x = r S x) → v ∈ C) ∧
        (∀ S T, concept_class_shatters C S → concept_class_shatters C T → S ≠ T →
          ∃ x ∈ S ∪ T, r S x ≠ r T x)) := by
  intro h
  have ha := AmpleBlock.pool_ample (Fin 57) AmpleTen.big_ample AmpleTen.small_ample AmpleTen.nested
  have hi := AmpleBlock.pool_high (Fin 57) AmpleTen.small_ample AmpleTen.nested AmpleTen.high
  obtain ⟨r,hr⟩ := h _ ha hi
  have lg : (AmpleTen.family AmpleTen.small).card < Fintype.card (Fin 57) := by
    rw [AmpleTen.family_card, AmpleTen.small_size, Fintype.card_fin]
    decide
  exact AmpleBlock.no_pool_map AmpleTen.big_ample AmpleTen.small_ample AmpleTen.nested
    AmpleTen.impossible lg (r := r) hr
