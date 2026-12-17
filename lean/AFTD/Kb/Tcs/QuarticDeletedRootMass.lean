import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticDeletedCycleOmissions
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# quartic_deleted_root_mass

Topic: graphs   Node: 2a51dbf77bfb

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. A pinned word zero at the root vanishes on the root star. Lift even subsets from the induced graph, preserving intersections. Its odd vertices are the four neighbors, so the tree intersection count applies.

In a connected simple quartic graph of order at least five, pin an edge at v. The number of ordered compatible pairs of pinned words with zero local projection at v equals modulo four the number of unordered partitions into two spanning trees after deleting v.
-/

open Finset
set_option maxHeartbeats 5400000
set_option maxRecDepth 4000
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected) (v : I)

def back (e : (drop G v).edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.val,by
    obtain ⟨a,b,h,g,_⟩ := ends (drop G v) e
    rw [h]
    exact g⟩

lemma back_inj : Function.Injective (back G v) := by
  intro e f q
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val q))

lemma back_mem (i : Out v) (e : (drop G v).edgeSet) :
    i.val∈(back G v e).val ↔ i∈e.val := by
  change i.val ∈ Sym2.map Subtype.val e.val ↔ _
  rw [Sym2.mem_map]
  exact ⟨by rintro ⟨j,h,t⟩;rwa [←Subtype.ext t],fun h => ⟨i,h,rfl⟩⟩

lemma back_off (e : (drop G v).edgeSet) : v∉(back G v e).val := by
  change v∉Sym2.map Subtype.val e.val
  rw [Sym2.mem_map]
  rintro ⟨j,_,h⟩
  exact j.property h

lemma back_surj (e : G.edgeSet) (h : v∉e.val) : ∃ f, back G v f=e := by
  obtain ⟨a,b,he,d,_⟩ := ends G e
  have u : a≠v := fun r => h (by simp [he,r])
  have t : b≠v := fun r => h (by simp [he,r])
  exact ⟨⟨s((⟨a,u⟩:Out v),(⟨b,t⟩:Out v)),d⟩,Subtype.ext he.symm⟩

def extendSet (X : Finset (drop G v).edgeSet) := X.image (back G v)

lemma extend_inj : Function.Injective (extendSet G v) :=
  Finset.image_injective (back_inj G v)

lemma extend_off (X : Finset (drop G v).edgeSet) (e : G.edgeSet) (h : e∈star G v) :
    e∉extendSet G v X := by
  intro t
  obtain ⟨f,_,rfl⟩ := mem_image.mp t
  exact back_off G v f ((mem_star _ _ _).mp h)

lemma extend_cycle (X : Finset (drop G v).edgeSet) :
    extendSet G v X∈family G ↔ X∈family (drop G v) := by
  have c (i : Out v) : ((extendSet G v X).filter fun e => i.val∈e.val).card=
      (X.filter fun e => i∈e.val).card := by
    symm
    apply card_bij (fun e _ => back G v e)
    · intro e h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h).1,
        (back_mem G _ _ _).mpr (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => back_inj G v h
    intro f hf
    obtain ⟨h,r⟩ := mem_filter.mp hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact ⟨e,mem_filter.mpr ⟨he,(back_mem G _ _ _).mp r⟩,rfl⟩
  rw [family_spec,family_spec]
  constructor
  · intro h i
    rw [←c];exact h _
  intro h i
  by_cases t : i=v
  · subst i
    have z : ((extendSet G v X).filter fun e => v∈e.val)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact extend_off G v X e ((mem_star G _ _).mpr (mem_filter.mp he).2) (mem_filter.mp he).1
    simp [z]
  have k := h ⟨i,t⟩
  rw [←c] at k
  exact k

lemma extend_inter (X Y : Finset (drop G v).edgeSet) :
    extendSet G v X ∩ extendSet G v Y ∈ family G ↔ X ∩ Y ∈ family (drop G v) := by
  rw [←extend_cycle G v,extendSet,extendSet,extendSet,image_inter _ _ (back_inj G v)]

lemma extend_range (X : Finset G.edgeSet) (h : ∀ e∈star G v, e∉X) :
    ∃ Y, extendSet G v Y=X := by
  refine ⟨univ.filter fun e => back G v e∈X,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2
  intro he
  obtain ⟨f,rfl⟩ := back_surj G v e (fun d => h e ((mem_star G v e).mpr d) he)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma pin_flat (hp : p∈star G v) (x : pinned G p) :
    (coding G reg p hc).X x v=0 ↔ ∀ e∈star G v, e∉dec x.val := by
  change proj G reg x.val v=0 ↔ _
  rw [flat G reg _ (pin_bd G p x) v]
  simp only [←enc_zero,enc_dec]
  constructor
  · intro h e he
    rw [h e he,←h p hp,pin_bit]
  intro h e he
  exact (h e he).trans (h _ (stars G reg v 0).property).symm

lemma on_drop (hp : p∈star G v) {A : Type*} [AddCommMonoid A] (f : Finset G.edgeSet → A) :
    (∑ x : pinned G p, if (coding G reg p hc).X x v=0 then f (dec x.val) else 0)=
      ∑ X ∈ family (drop G v), f (extendSet G v X) := by
  simp_rw [pin_flat G reg p hc v hp]
  rw [pin_sum G p (fun X => if ∀ e∈star G v, e∉X then f X else 0),←sum_filter]
  symm
  apply sum_bij (fun Y _ => extendSet G v Y)
  · intro Y h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(extend_cycle G v _).mpr h,extend_off G v Y p hp⟩,
      extend_off G v Y⟩
  · exact fun _ _ _ _ h => extend_inj G v h
  · intro X h
    obtain ⟨Y,rfl⟩ := extend_range G v X (mem_filter.mp h).2
    exact ⟨Y,(extend_cycle G _ _).mp (mem_filter.mp (mem_filter.mp h).1).1,rfl⟩
  · intros;rfl

end
end Q3798Graph

open scoped Classical in
theorem quartic_deleted_root_mass {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (v : I) (hp : p∈Q3798Graph.star G v) (n : 5 ≤ Fintype.card I) :
    let C := Q3798Graph.coding G reg p hc
    (∑ x, ∑ y, if C.X x v=0 ∧ C.X y v=0 ∧ Q3798Plane.compat (C.X x) (C.X y)
      then (1:ZMod 4) else 0)=
    (Nat.card (Q3798Graph.unord (Q3798Graph.drop G v) SimpleGraph.IsTree) : ZMod 4) := by
  classical
  let C := Q3798Graph.coding G reg p hc
  let D := Q3798Graph.drop G v
  let f (X Y : Finset G.edgeSet) : ZMod 4 := if X∩Y∈Q3798Graph.family G then 1 else 0
  let g (X : Finset G.edgeSet) : ZMod 4 :=
    ∑ y : Q3798Graph.pinned G p, if C.X y v=0 then f X (Q3798Graph.dec y.val) else 0
  have inner (x : Q3798Graph.pinned G p) :
      (∑ y, if C.X x v=0 ∧ C.X y v=0 ∧ Q3798Plane.compat (C.X x) (C.X y)
      then (1:ZMod 4) else 0)= if C.X x v=0 then g (Q3798Graph.dec x.val) else 0 := by
    by_cases z : C.X x v=0
    · rw [if_pos z]
      unfold g
      refine sum_congr rfl fun y _ => ?_
      simp only [z,true_and,ite_and,f,C,Q3798Graph.compat_dec]
    simp [z]
  dsimp only
  rw [sum_congr rfl (fun x _ => inner x),Q3798Graph.on_drop G reg p hc v hp g,
    quartic_tree_intersection_count D (by rw [Q3798Graph.noVertex];omega)
      (Q3798Graph.drop_size G reg v n) (Q3798Graph.odd_drop G reg v)]
  refine sum_congr rfl fun X _ => ?_
  unfold g
  rw [Q3798Graph.on_drop G reg p hc v hp (f _)]
  refine sum_congr rfl fun Y _ => ?_
  simp only [f,Q3798Graph.extend_inter,D]
