import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCorePositiveConnectedSubsetMassBoundaryDeck
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreNestedPercolationComponentJointLaw
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# two_mass_connected_deck_determines_rooted_subset_class_sums

Topic: graphs   Node: e3bb0d1fbe48

Provenance: helper lemma. Fixed-core reconstruction, arXiv:2612.02091v1, Appendix F.1 (root-mass-class sums) and Proposition 4.5.

For any finite unit tree and two allocations taking the same two possible vertex masses, the connected-subset deck indexed by vertex count, outer boundary size and mass determines all planted attachment-subset span histograms summed over roots of each mass, including zero mass.
-/

open Finset SimpleGraph SaturatedCutMetric
namespace RootMask
open CorePercolation
variable {v m : ℕ}
noncomputable def score (G : SimpleGraph (Fin v)) (a : Fin m → Fin v) (c k z : ℕ) : ℕ :=
  ∑ r : Fin v,∑ h : Fin v → Fin 3,if coreLocationWeight a r=c ∧ r∈early h then
    massColor 1 0 z h*(contents G a r (early h)).choose k else 0

theorem binary (h : Fin v → Fin 3) (z : ℕ) : early h=late h ∨ massColor 1 0 z h=0 := by
  classical
  by_cases x : ∃ y,h y=1
  · obtain ⟨y,hy⟩:=x
    exact Or.inr (prod_eq_zero (mem_univ y) (by simp [colorWeight,hy] : colorWeight 1 0 z (h y)=0))
  · left; ext y
    have ne : h y≠1:=fun eq => x ⟨y,eq⟩
    simp only [early,late,mem_filter,mem_univ,true_and]
    have bound := (h y).isLt
    omega

private theorem allowed (G : SimpleGraph (Fin v)) (ht : G.IsTree) (r : Fin v) (K : Finset (Fin v))
    (S : Finset (Fin v)) : rootHull G r S⊆K ↔ r∈K ∧ S⊆component G r K := by
  constructor
  · intro h
    refine ⟨h (tree_metric_hull_extensive G _ (mem_insert_self ..)),?_⟩
    intro y hy
    apply (component_mem ..).mpr; intro x hx
    exact h (tree_metric_hull_mem.mpr ⟨r,mem_insert_self ..,y,mem_insert_of_mem hy,(core_interval_mem ..).mp hx⟩)
  · rintro ⟨hr,hs⟩
    apply Finset.Subset.trans _ (component_sub G r K)
    apply tree_metric_hull_le_connected ht (component_connected G ht r K hr)
    apply insert_subset _ hs
    apply (component_mem ..).mpr
    intro y hy
    have dd:=(core_interval_mem ..).mp hy; rw [SimpleGraph.dist_self] at dd
    have he:=ht.connected.dist_eq_zero_iff.mp (by omega : G.dist r y=0)
    exact he ▸ hr

private theorem choose_labels (a : Fin m → Fin v) (C : Finset (Fin v)) (k : ℕ) :
    (CorePercolation.charge a C).choose k=∑ S∈(univ : Finset (Fin m)).powersetCard k,if S.image a⊆C then 1 else 0 := by
  classical
  change (univ.filter (fun i => a i∈C)).card.choose k=_
  rw [←card_powersetCard,←card_filter]
  congr 1
  ext S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  have iff_ : S⊆univ.filter (fun i => a i∈C) ↔ S.image a⊆C := by
    constructor
    · intro h x hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx; exact (mem_filter.mp (h hi)).2
    · intro h i hi; exact mem_filter.mpr ⟨mem_univ _,h (mem_image_of_mem a hi)⟩
  rw [iff_,and_comm]

private theorem shell (U : Finset (Fin v)) (z : ℕ) :
    (∑ h : Fin v → Fin 3,if U⊆early h then massColor 1 0 z h else 0)=(1+z)^(v-U.card) := by
  simpa using frozen_sum U ∅ (by simp) 1 0 z

theorem by_subsets (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a : Fin m → Fin v) (c k z : ℕ) :
    score G a c k z=∑ r : Fin v,∑ S∈(univ : Finset (Fin m)).powersetCard k,
      if coreLocationWeight a r=c then (1+z)^(v-(rootHull G r (S.image a)).card) else 0 := by
  classical
  unfold score
  apply sum_congr rfl; intro r _
  by_cases root : coreLocationWeight a r=c
  · simp only [root,true_and,if_true]
    have one (h : Fin v → Fin 3) :
        (if r∈early h then massColor 1 0 z h*(contents G a r (early h)).choose k else 0)=
        ∑ S∈(univ : Finset (Fin m)).powersetCard k,if rootHull G r (S.image a)⊆early h then massColor 1 0 z h else 0 := by
      change (if r∈early h then _*(CorePercolation.charge a (component G r (early h))).choose k else 0)=_
      rw [choose_labels,mul_sum]
      by_cases ok:r∈early h
      · rw [if_pos ok]
        apply sum_congr rfl; intro S _; simp [allowed G ht,ok,mul_ite]
      · simp [ok,allowed G ht]
    simp_rw [one]; rw [sum_comm]
    exact sum_congr rfl (fun S _ => shell _ z)
  · simp [root]

noncomputable def rootedCell (G : SimpleGraph (Fin v)) (a : Fin m → Fin v) (c k l : ℕ) :=
  ∑ r : Fin v,if coreLocationWeight a r=c then
    (((univ : Finset (Fin m)).powersetCard k).filter (fun S => (rootHull G r (S.image a)).card=l)).card else 0

private theorem coefficients {I : Type*} [Fintype I] (u v a b : I → ℕ)
    (h : ∀ z : ℕ,∑ i,a i*(1+z)^(u i)=∑ i,b i*(1+z)^(v i)) (k : ℕ) :
    (∑ i,if u i=k then a i else 0)=(∑ i,if v i=k then b i else 0) := by
  classical
  open Polynomial in
  let P (n w : I → ℕ):=∑ i,Polynomial.monomial (n i) (w i : ℤ)
  have eq : P u a=P v b := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inf:=Set.infinite_range_of_injective (show Function.Injective (fun z : ℕ => (1+(z : ℤ))) from fun x y e => Nat.cast_injective (add_left_cancel e))
    apply inf.mono
    rintro x ⟨z,rfl⟩
    change (P u a).eval (1+(z : ℤ))=(P v b).eval (1+(z : ℤ))
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
    exact_mod_cast h z
  have co:=congrArg (fun F : Polynomial ℤ => F.coeff k) eq
  simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial] at co
  exact_mod_cast co

theorem recover (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a b : Fin m → Fin v) (c k : ℕ)
    (h : ∀ z,score G a c k z=score G b c k z) (l : ℕ) : rootedCell G a c k l=rootedCell G b c k l := by
  classical
  let S:=(univ : Finset (Fin m)).powersetCard k
  let I:=Fin v × ↥S
  let d (w : Fin m → Fin v) (i : I):=(rootHull G i.1 (i.2.1.image w)).card
  let wt (w : Fin m → Fin v) (i : I):ℕ:=if coreLocationWeight w i.1=c then 1 else 0
  have step (w : Fin m → Fin v) (z) : (∑ i : I,wt w i*(1+z)^(v-d w i))=score G w c k z := by
    rw [by_subsets G ht,Fintype.sum_prod_type]
    apply sum_congr rfl; intro r _; dsimp only [wt,d]
    rw [univ_eq_attach,sum_attach S (fun U => (if coreLocationWeight w r=c then 1 else 0)*(1+z)^(v-(rootHull G r (U.image w)).card))]
    simp [ite_mul,S]
  have cod (w : Fin m → Fin v) (hl : l≤v) : (∑ i : I,if v-d w i=v-l then wt w i else 0)=rootedCell G w c k l := by
    rw [Fintype.sum_prod_type]; unfold rootedCell
    apply sum_congr rfl; intro r _
    have sz (U : Finset (Fin m)) : (rootHull G r (U.image w)).card≤v:=by simpa using card_le_univ (rootHull G r (U.image w))
    have eq_ (U : Finset (Fin m)) : (v-(rootHull G r (U.image w)).card=v-l) ↔ (rootHull G r (U.image w)).card=l := by have := sz U; omega
    dsimp only [wt,d]
    rw [univ_eq_attach,sum_attach S (fun U => if v-(rootHull G r (U.image w)).card=v-l then (if coreLocationWeight w r=c then 1 else 0) else 0)]
    by_cases root:coreLocationWeight w r=c
    · simp only [root,if_true,eq_,card_filter,S]
    · simp only [root,if_false,ite_self,sum_const_zero]
  by_cases hl:l≤v
  · have H:=coefficients (fun i => v-d a i) (fun i => v-d b i) (wt a) (wt b) (fun z => (step a z).trans ((h z).trans (step b z).symm)) (v-l)
    simpa only [cod a hl,cod b hl] using H
  · have empty (w : Fin m → Fin v) (r) : (S.filter (fun U => (rootHull G r (U.image w)).card=l))=∅ := by
      apply filter_eq_empty_iff.mpr; intro U _ eq
      have bound:=card_le_univ (rootHull G r (U.image w)); simp only [Fintype.card_fin] at bound
      omega
    simp only [rootedCell,←show S=(univ : Finset (Fin m)).powersetCard k from rfl,empty,card_empty,ite_self,sum_const_zero]
end RootMask

open Finset SimpleGraph CorePercolation
namespace RootMask
variable {v m : ℕ}

open Classical in
private theorem regroup (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a : Fin m → Fin v) (c k z : ℕ) :
    score G a c k z=∑ C : Finset (Fin v),if (G.induce (C : Set (Fin v))).Connected then
      (C.filter (fun r => coreLocationWeight a r=c)).card*(CorePercolation.charge a C).choose k*
        z^(boundary G C).card*(1+z)^(v-C.card-(boundary G C).card) else 0 := by
  classical
  let mask (C : Finset (Fin v)) (h : Fin v → Fin 3):=C⊆early h ∧ Disjoint (boundary G C) (late h)
  let E (r : Fin v) (h : Fin v → Fin 3) (C : Finset (Fin v)):=if
      (G.induce (C : Set (Fin v))).Connected ∧ r∈C ∧ coreLocationWeight a r=c ∧ mask C h
      then massColor 1 0 z h*(CorePercolation.charge a C).choose k else 0
  have row (r) (h) : (if coreLocationWeight a r=c ∧ r∈early h then massColor 1 0 z h*(contents G a r (early h)).choose k else 0)=∑ C,E r h C := by
    rcases binary h z with eq|zero_
    · let C:=component G r (early h)
      have good (D : Finset (Fin v)) :
          ((G.induce (D : Set (Fin v))).Connected ∧ r∈D ∧ coreLocationWeight a r=c ∧ mask D h) ↔
          (coreLocationWeight a r=c ∧ r∈early h ∧ D=C) := by
        dsimp only [mask]; rw [←eq]
        constructor
        · rintro ⟨co,mem,tag,ms⟩
          exact ⟨tag,ms.1 mem,((component_eq_iff G ht r _ D co mem).mpr ms).symm⟩
        · rintro ⟨tag,root,rfl⟩
          have co:=component_connected G ht r (early h) root
          have mem : r∈C := by
            apply (component_mem ..).mpr; intro x hx
            have dd:=(core_interval_mem ..).mp hx; rw [SimpleGraph.dist_self] at dd
            exact (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist r x=0)) ▸ root
          exact ⟨co,mem,tag,(component_eq_iff G ht r _ C co mem).mp rfl⟩
      have one (D : Finset (Fin v)) : E r h D=(if coreLocationWeight a r=c ∧ r∈early h then if D=C then massColor 1 0 z h*(CorePercolation.charge a D).choose k else 0 else 0) := by
        by_cases ok : coreLocationWeight a r=c ∧ r∈early h
        · by_cases same : D=C
          · exact (if_pos ((good D).mpr ⟨ok.1,ok.2,same⟩)).trans (by simp [ok,same])
          · exact (if_neg (fun prop => same ((good D).mp prop).2.2)).trans (by simp [ok,same])
        · exact (if_neg (fun prop => ok ⟨((good D).mp prop).1,((good D).mp prop).2.1⟩)).trans (by simp [ok])
      simp_rw [one]
      by_cases ok : coreLocationWeight a r=c ∧ r∈early h
      · simp only [ok,true_and,if_true,sum_ite_eq',mem_univ,C,contents,CorePercolation.charge]
      · simp [ok]
    · simp [E,zero_]
  have col (C : Finset (Fin v)) : (∑ h,∑ r,E r h C)=if (G.induce (C : Set (Fin v))).Connected then
      (C.filter (fun r => coreLocationWeight a r=c)).card*(CorePercolation.charge a C).choose k*z^(boundary G C).card*(1+z)^(v-C.card-(boundary G C).card) else 0 := by
    by_cases live:(G.induce (C : Set (Fin v))).Connected
    · have single (h : Fin v → Fin 3) : (∑ r,E r h C)=(if mask C h then massColor 1 0 z h else 0)*
          ((C.filter (fun r => coreLocationWeight a r=c)).card*(CorePercolation.charge a C).choose k) := by
        by_cases ho : mask C h
        · have filt : univ.filter (fun r => r∈C ∧ coreLocationWeight a r=c)=C.filter (fun r => coreLocationWeight a r=c) := by ext; simp
          simp only [E,live,true_and,ho,and_true,if_true,←sum_filter,filt,sum_const,nsmul_eq_mul]
          simp only [Nat.cast_id]; ac_rfl
        · simp [E,ho]
      simp_rw [single]
      rw [←sum_mul,if_pos live]
      have dj : Disjoint C (boundary G C) := Finset.disjoint_left.mpr (fun _ hx h => ((mem_boundary ..).mp h).1 hx)
      have val:=frozen_sum C (boundary G C) dj 1 0 z
      change (∑ h,if mask C h then massColor 1 0 z h else 0)=_ at val
      rw [val,Fintype.card_fin]; ring
    · simp [E,live]
  unfold score; simp_rw [row]
  calc _=∑ C,∑ h,∑ r,E r h C := by rw [sum_comm]; simp_rw [sum_comm (f:=fun r C => E r _ C)]; rw [sum_comm]
       _=_ := sum_congr rfl (fun C _ => col C)

private theorem subset_mass (a : Fin m → Fin v) (C : Finset (Fin v)) :
    (∑ x∈C,coreLocationWeight a x)=CorePercolation.charge a C := by
  simp only [coreLocationWeight,CorePercolation.charge,card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  simp [eq_comm]

noncomputable def binaryCount (lo hi c k s : ℕ) : ℕ :=
  if c=hi then (s-lo*k)/(hi-lo) else if c=lo then k-(s-lo*k)/(hi-lo) else 0

private theorem root_count (a : Fin m → Fin v) (lo hi : ℕ) (lt : lo<hi)
    (two : ∀ x,coreLocationWeight a x=lo ∨ coreLocationWeight a x=hi) (c : ℕ) (C : Finset (Fin v)) :
    (C.filter (fun r => coreLocationWeight a r=c)).card=binaryCount lo hi c C.card (CorePercolation.charge a C) := by
  let W:=coreLocationWeight a
  let T:=C.filter (fun x => W x=hi)
  have item (x : Fin v) : W x=lo+(if W x=hi then hi-lo else 0) := by rcases two x with h|h <;> simp [W,h,lt.ne] <;> omega
  have identity : CorePercolation.charge a C=lo*C.card+T.card*(hi-lo) := by
    rw [←subset_mass]
    change (∑ x∈C,W x)=_
    rw [sum_congr rfl (fun x _ => item x),sum_add_distrib,←sum_filter]
    simp [T,Nat.mul_comm]
  have value : (CorePercolation.charge a C-lo*C.card)/(hi-lo)=T.card := by
    rw [identity,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by omega : 0<hi-lo)]
  unfold binaryCount; rw [value]
  by_cases high:c=hi
  · simp [high,T,W]
  · by_cases low:c=lo
    · have complement : C.filter (fun r => coreLocationWeight a r=c)=C\T := by
        ext x; simp only [mem_filter,mem_sdiff,T,W]
        rcases two x with h|h <;> simp [h,low,lt.ne,lt.ne']
      rw [complement,card_sdiff_of_subset (filter_subset ..),if_neg high,if_pos low]
    · have empty : C.filter (fun r => coreLocationWeight a r=c)=∅ := by
        apply filter_eq_empty_iff.mpr; intro x _ eq; exact (two x).elim (fun h => low (eq.symm.trans h)) (fun h => high (eq.symm.trans h))
      simp [empty,high,low]
end RootMask

open Finset SimpleGraph CorePercolation RootMask in
theorem two_mass_connected_deck_determines_rooted_subset_class_sums {v m : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a b : Fin m → Fin v)
    (lo hi : ℕ) (lt : lo<hi)
    (ha : ∀ x,coreLocationWeight a x=lo ∨ coreLocationWeight a x=hi)
    (hb : ∀ x,coreLocationWeight b x=lo ∨ coreLocationWeight b x=hi)
    (deck : ∀ i j s,connectedDeck G a i j s=connectedDeck G b i j s) (c k l : ℕ) :
    RootMask.rootedCell G a c k l=RootMask.rootedCell G b c k l := by
  classical
  apply recover G ht a b c k _ l
  intro z
  let val (i j s : ℕ):=binaryCount lo hi c i s*s.choose k*z^j*(1+z)^(v-i-j)
  let key (w : Fin m → Fin v) (C : Finset (Fin v)):= (C.card,(boundary G C).card,CorePercolation.charge w C)
  let K:=(univ.image (key a))∪(univ.image (key b))
  have tr (w : Fin m → Fin v) (two : ∀ x,coreLocationWeight w x=lo ∨ coreLocationWeight w x=hi)
      (in_ : ∀ C,key w C∈K) : score G w c k z=∑ t∈K,connectedDeck G w t.1 t.2.1 t.2.2*val t.1 t.2.1 t.2.2 := by
    rw [regroup G ht]
    have row (C : Finset (Fin v)) : (if (G.induce (C : Set (Fin v))).Connected then
      (C.filter (fun r => coreLocationWeight w r=c)).card*(CorePercolation.charge w C).choose k*z^(boundary G C).card*(1+z)^(v-C.card-(boundary G C).card) else 0)=
      ∑ t∈K,if key w C=t ∧ (G.induce (C : Set (Fin v))).Connected then val t.1 t.2.1 t.2.2 else 0 := by
      rw [sum_eq_single (key w C)]
      · simp only [true_and,root_count w lo hi lt two,val,key]
      · intro u _ ne; simp [Ne.symm ne]
      · exact fun no => (no (in_ C)).elim
    simp_rw [row]; rw [sum_comm]
    apply sum_congr rfl; rintro ⟨i,j,s⟩ _
    unfold connectedDeck
    rw [card_filter,sum_mul]
    apply sum_congr rfl; intro C _
    simp only [key,Prod.mk.injEq,ite_mul,one_mul,zero_mul]
    by_cases vc:C.card=i <;> by_cases bc:(boundary G C).card=j <;> by_cases co:(G.induce (C : Set (Fin v))).Connected <;>
      by_cases sc:CorePercolation.charge w C=s <;> simp [vc,bc,co,sc]
  rw [tr a ha (fun C => mem_union_left _ (mem_image_of_mem _ (mem_univ C))),
    tr b hb (fun C => mem_union_right _ (mem_image_of_mem _ (mem_univ C)))]
  simp only [deck]
