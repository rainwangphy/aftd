import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.TransversalExposedRowsDisjointLeavesSaturationFormula
import AFTD.Kb.Tcs.LeafError
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.C

/-!
# transversal_disjoint_private_padding_deficit

Topic: combinatorics   Node: 83ea92789673

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Add one full leaf per designated color with mutually disjoint fresh padding. If every exposed row has at least as many designated colors as there are core rows, the deficit is the core count minus the transversal number of the unexposed rows; each leaf contributes at most 1/(2r²) to the Poisson quadratic error.
-/

open Finset
namespace TransversalPad
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
theorem tau_le {F : Finset (Finset V)} {T : Finset V} (h : ∀ R∈F,(T∩R).Nonempty) :
    finset_transversal_number F ≤ T.card :=
  Nat.sInf_le (s:={k | ∃ X : Finset V,(∀ E∈F,(X∩E).Nonempty) ∧ X.card=k}) ⟨T,h,rfl⟩
theorem tau_embed (F : Finset (Finset V)) (ne : ∀ E∈F,E.Nonempty) (f : V → W) (hf : Function.Injective f) :
    finset_transversal_number (F.image (fun E => E.image f))=finset_transversal_number F := by
  obtain ⟨T,t,tt⟩ := TransversalClone.hit_card F ne
  obtain ⟨Z,z,zz⟩ := TransversalClone.hit_card (F.image (fun E => E.image f))
    (by intro R r; obtain ⟨E,e,rfl⟩ := mem_image.mp r; exact (ne E e).image f)
  have less := card_le_card (uniform_transversal_weight_injective_relabel_image_pre_subset f Z)
  rw [card_image_of_injective _ hf] at less
  exact le_antisymm ((tau_le ((uniform_transversal_weight_injective_relabel_image_hits_iff F f hf T).mpr t)).trans (card_image_le.trans_eq tt))
    ((tau_le (uniform_transversal_weight_injective_relabel_hits_pre F f Z z)).trans (less.trans_eq zz))
def put {r : ℕ} (j : Fin r) (x : V) : V × Fin r := (x,j)
def leaf (r : ℕ) (x : V) : Finset (V × Fin r) := {x} ×ˢ univ
theorem put_inj {r : ℕ} (j : Fin r) : Function.Injective (put (V:=V) j) := fun _ _ h => congrArg Prod.fst h
theorem leaf_inj {r : ℕ} (j : Fin r) : Function.Injective (leaf (V:=V) r) := by
  intro x y h; have a : (x,j)∈leaf r y := h ▸ (by simp [leaf] : (x,j)∈leaf r x)
  symm; simpa [leaf] using a
theorem leaf_union (r : ℕ) (C : Finset V) : (C.image (leaf r)).biUnion id = C ×ˢ (univ : Finset (Fin r)) := by
  ext ⟨x,j⟩; simp [leaf]
theorem leaf_dis (r : ℕ) (C : Finset V) : ((C.image (leaf r)) : Set (Finset (V×Fin r))).PairwiseDisjoint id := by
  intro X hx Y hy neq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx; obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  apply disjoint_left.mpr; rintro ⟨z,i⟩ h0 h1
  have hzx : z=x := by symm; simpa [leaf] using h0
  have hzy : z=y := by symm; simpa [leaf] using h1
  exact neq (congrArg (leaf r) (hzx.symm.trans hzy))
theorem touch {r : ℕ} (j : Fin r) (E : Finset V) (x : V) : ¬Disjoint (E.image (put j)) (leaf r x) ↔ x∈E := by
  rw [not_disjoint_iff]; constructor
  · rintro ⟨v,vv,vl⟩; obtain ⟨y,ye,rfl⟩ := mem_image.mp vv
    have yx : y=x := by symm; simpa [put,leaf] using vl
    exact yx ▸ ye
  · intro h; exact ⟨put j x,mem_image_of_mem _ h,by simp [put,leaf]⟩
theorem counts {r : ℕ} (j : Fin r) (F : Finset (Finset V)) (C : Finset V)
    (ne : ∀ E∈F,E.Nonempty) (rich : ∀ E∈F,¬ Disjoint E C → F.card ≤ (E∩C).card) (width : 2≤r) :
    let G := F.image (fun E => E.image (put j))
    let L := C.image (leaf r)
    (G∪L).card-finset_transversal_number (G∪L) = F.card-finset_transversal_number (F.filter (fun E => Disjoint E C)) := by
  classical
  let G := F.image (fun E => E.image (put j))
  let L := C.image (leaf r)
  change (G∪L).card-finset_transversal_number (G∪L) = _
  have one : G.card=F.card := card_image_of_injective _ (image_injective (put_inj j))
  have dis : Disjoint G L := by
    apply disjoint_left.mpr; intro Y hY hy
    obtain ⟨E,e,rfl⟩ := mem_image.mp hY
    obtain ⟨x,_,eq⟩ := mem_image.mp hy
    obtain ⟨i,ij⟩ : ∃ i : Fin r,i≠j := by
      letI : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
      exact exists_ne j
    have h : (x,i)∈E.image (put j) := eq ▸ (by simp [leaf] : (x,i)∈leaf r x)
    obtain ⟨z,_,eq'⟩ := mem_image.mp h
    exact ij (congrArg Prod.snd eq').symm
  have easy : ∀ E∈G,E.Nonempty := by
    intro R r; obtain ⟨E,e,rfl⟩ := mem_image.mp r; exact (ne E e).image _
  have leaves : ∀ B∈L,B.Nonempty := by
    intro B b; obtain ⟨x,_,rfl⟩ := mem_image.mp b; exact ⟨put j x,by simp [put,leaf]⟩
  have num := transversal_exposed_rows_disjoint_leaves_saturation_formula G L easy leaves (leaf_dis r C) (by
    intro R hR hr
    obtain ⟨E,e,rfl⟩ := mem_image.mp hR
    obtain ⟨B,b,meet⟩ := hr; obtain ⟨x,xc,rfl⟩ := mem_image.mp b
    have xe := (touch j E x).mp meet
    have mc := rich E e (not_disjoint_iff.mpr ⟨x,xe,xc⟩)
    have inc : (E∩C).image (leaf r) ⊆ L.filter (fun B => ¬Disjoint (E.image (put j)) B) := by
      intro B b; obtain ⟨y,hy,rfl⟩ := mem_image.mp b
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hy).2,(touch j E y).mpr (mem_inter.mp hy).1⟩
    have c := card_le_card inc
    rw [card_image_of_injective _ (leaf_inj j)] at c
    exact (card_filter_le ..).trans (one.le.trans (mc.trans c)))
  have rem : G.filter (fun E => ∀ B∈L,Disjoint E B) = (F.filter (fun E => Disjoint E C)).image (fun E => E.image (put j)) := by
    ext R
    constructor
    · intro h; obtain ⟨rr,disj⟩ := mem_filter.mp h; obtain ⟨E,e,rfl⟩ := mem_image.mp rr
      refine mem_image.mpr ⟨E,mem_filter.mpr ⟨e,disjoint_left.mpr ?_⟩,rfl⟩
      intro x xe xc; exact ((touch j E x).mpr xe) (disj _ (mem_image_of_mem _ xc))
    · intro h; obtain ⟨E,e,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp e).1,?_⟩
      intro B b; obtain ⟨x,xc,rfl⟩ := mem_image.mp b
      by_contra h; exact disjoint_left.mp (mem_filter.mp e).2 ((touch j E x).mp h) xc
  rw [rem,tau_embed _ (fun E e => ne E (mem_filter.mp e).1) _ (put_inj j)] at num
  rw [num,card_union_of_disjoint dis,one]; omega
theorem error_bound {r : ℕ} (j : Fin r) (F : Finset (Finset V)) (C : Finset V) :
    leaf_error r (F.image (fun E => E.image (put j))) (C.image (leaf r)) ≤ C.card*(1/(r:ℝ))^2/2 := by
  classical
  unfold leaf_error; rw [sum_image (fun _ _ _ _ h => leaf_inj j h)]
  have le_ (x) (_ : x∈C) : ((leaf r x ∩ (F.image (fun E => E.image (put j))).biUnion id).card:ℝ) ≤ 1 := by
    have sub : leaf r x ∩ (F.image (fun E => E.image (put j))).biUnion id ⊆ {put j x} := by
      intro y hy; obtain ⟨yl,yc⟩ := mem_inter.mp hy
      obtain ⟨R,rr,yr⟩ := mem_biUnion.mp yc; obtain ⟨E,_,rfl⟩ := mem_image.mp rr
      obtain ⟨z,_,rfl⟩ := mem_image.mp yr
      have zx : z=x := by symm; simpa [put,leaf] using yl
      simp [zx]
    exact_mod_cast (show (leaf r x ∩ (F.image (fun E => E.image (put j))).biUnion id).card ≤ 1 by simpa using card_le_card sub)
  calc _ ≤ ∑ _∈C,(1/(r:ℝ))^2/2 := by
             apply sum_le_sum; intro x hx; apply div_le_div_of_nonneg_right _ (by norm_num)
             exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_ x hx) (by positivity)) _
       _ = _ := by simp; ring
end TransversalPad

open TransversalPad Finset in
open scoped Classical in
theorem transversal_disjoint_private_padding_deficit {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (j : Fin r) (F : Finset (Finset V)) (C : Finset V)
    (ne : ∀ E∈F,E.Nonempty) (rich : ∀ E∈F,¬ Disjoint E C → F.card ≤ (E∩C).card) (width : 2≤r) :
    let G := F.image (fun E => E.image (put j))
    let L := C.image (leaf r)
    (G∪L).card-finset_transversal_number (G∪L) = F.card-finset_transversal_number (F.filter (fun E => Disjoint E C)) := by
  exact TransversalPad.counts j F C ne rich width
