import AFTD.Prelude
import AFTD.Kb.Tcs.TreePartitionForestPins
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.F

/-!
# quartic_star_turn_forest_formula

Topic: graphs   Node: 0d8e544b9e19

Provenance: original. Related work: OP-3798. The fixed-turn version of tree_partition_forest_pins, allowing arbitrary pins off the star. Motivated by the order seventeen failure of the two-bit test.

For any finite simple quartic graph G on at least five vertices, fix a vertex v, a pair L of incident edges, and any edge set A on the graph D obtained by deleting v. Count edge sets X forming a Hamilton cycle with Hamilton complement, meeting the star of v in exactly L and avoiding the image of A. This count modulo two equals the number modulo two of even edge sets C in D for which removing A leaves forests on both C and its complement, and the latter forest contains a subset with odd-degree vector the restriction to D of the boundary of L. A forest means a set containing just one even subset. The subset existence test amounts to joining the two other ends of L.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
namespace Q3798Join
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (v : I)

def liftY (L : Finset G.edgeSet) (Y : Finset (drop G v).edgeSet) := extendSet G v Y ∪ L
lemma lift_out (Y : Finset (drop G v).edgeSet) :
    Disjoint (extendSet G v Y) (Q3798Graph.star G v) :=
  disjoint_left.mpr fun e he hs => extend_off G v Y e hs he

lemma lift_inter {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v)
    (Y : Finset (drop G v).edgeSet) :
    liftY G v L Y ∩ Q3798Graph.star G v=L := by
  ext e
  have a := @hl e
  have b := extend_off G v Y e
  simp only [liftY,mem_inter,mem_union]
  tauto

lemma lift_back {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v)
    (Y : Finset (drop G v).edgeSet) (e : (drop G v).edgeSet) :
    back G v e ∈ liftY G v L Y ↔ e ∈ Y := by
  have h : back G v e∉L := fun z => back_off G v e ((mem_star _ _ _).mp (hl z))
  simp [liftY,extendSet,h,mem_image_of_mem,mem_image,back_inj G v|>.eq_iff]

lemma lift_comp {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v)
    (Y : Finset (drop G v).edgeSet) :
    (liftY G v L Y)ᶜ=liftY G v (Q3798Graph.star G v \ L) Yᶜ := by
  ext e
  by_cases h : e∈Q3798Graph.star G v
  · simp [liftY,extend_off G v Y e h,extend_off G v Yᶜ e h,h]
  · obtain ⟨f,rfl⟩ := back_surj G v e (by rwa [←mem_star])
    rw [mem_compl,lift_back G v hl,lift_back G v sdiff_subset,mem_compl]

lemma lift_bd {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v)
    (c : L.card=2) (Y : Finset (drop G v).edgeSet) :
    liftY G v L Y ∈ family G ↔
    bd (drop G v) (enc Y) = (fun i : Out v => bd G (enc L) i.val) := by
  have a : enc (liftY G v L Y)=enc (extendSet G v Y)+enc L := by
    funext e
    by_cases h : e∈L
    · simp [liftY,enc,h,extend_off G v Y e (hl h)]
    simp [liftY,enc,h]
  have b (i : Out v) : bd G (enc (extendSet G v Y)) i.val = bd (drop G v) (enc Y) i := by
    rw [bd_count,bd_count,←graph_degree,←graph_degree,extend_degree]
  have z : bd G (enc (liftY G v L Y)) v=0 := by
    rw [bd_count,show (liftY G v L Y).filter (fun e => v∈e.val)=L from by
      exact (show _ = liftY G v L Y ∩ Q3798Graph.star G v from by ext; simp [mem_star]).trans (lift_inter G v hl Y),c]
    decide
  have d : ∀ a b : F, a+b=0 ↔ a=b := by decide
  rw [even_mem]
  constructor
  · intro h
    rw [a,bd_add] at h
    funext i
    have e := congrFun h i.val
    rwa [Pi.add_apply,b,Pi.zero_apply,d] at e
  intro h
  funext i
  by_cases hi : i=v
  · subst i;exact z
  let j : Out v := ⟨i,hi⟩
  rw [a,bd_add,Pi.add_apply,Pi.zero_apply,d]
  exact (b j).trans (congrFun h j)

lemma noCycle (X : Finset G.edgeSet) :
    Q3798.cnt (family G) X=1 ↔ ∀ Z∈family G, Z⊆X → Z=∅ := by
  have e : ∅∈(family G).filter (fun Z => Z⊆X) := by
    simp [even_mem,bd,enc,funext_iff]
  rw [Q3798.cnt,card_eq_one]
  constructor
  · rintro ⟨Z,h⟩ U hU hX
    have i : U∈(family G).filter (fun Z => Z⊆X) := mem_filter.mpr ⟨hU,hX⟩
    rw [h,mem_singleton] at e i
    exact i.trans e.symm
  intro h
  exact ⟨∅,by ext Z; rw [mem_singleton]; exact ⟨fun k => h _ (mem_filter.mp k).1
    (mem_filter.mp k).2,fun k => k.symm ▸ e⟩⟩

lemma twoCycle (X : Finset G.edgeSet) (x : X∈family G) (ne : X≠∅) :
    Q3798.cnt (family G) X=2 ↔ ∀ Z∈family G, Z⊆X → Z=∅ ∨ Z=X := by
  let U := (family G).filter fun Z => Z ⊆ X
  have h : ({X,∅} : Finset (Finset G.edgeSet)) ⊆ U := by
    intro Y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact mem_filter.mpr ⟨x,Subset.rfl⟩
    · simp [U,even_mem,bd,enc,funext_iff]
  have c : ({X,∅} : Finset (Finset G.edgeSet)).card=2 := card_pair ne
  change U.card=2 ↔ _
  constructor
  · intro k Z hz hZ
    have m : Z∈U := mem_filter.mpr ⟨hz,hZ⟩
    rw [←eq_of_subset_of_card_le h (by omega),mem_insert,mem_singleton] at m
    exact m.symm
  intro r
  have s : U⊆{X,∅} := by
    intro Y hY
    rw [mem_insert,mem_singleton]
    exact (r Y (mem_filter.mp hY).1 (mem_filter.mp hY).2).symm
  rw [Subset.antisymm s h,c]

lemma cycleLift {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v)
    (c : L.card=2) (Y : Finset (drop G v).edgeSet) (x : liftY G v L Y ∈ family G) :
    Q3798.cnt (family G) (liftY G v L Y)=2 ↔ Q3798.cnt (family (drop G v)) Y=1 := by
  let X := liftY G v L Y
  have h : L⊆X := subset_union_right
  have ne : X≠∅ := by
    have a := card_le_card h
    intro e
    rw [e,card_empty] at a
    omega
  rw [twoCycle G _ x ne,←extend_count,noCycle]
  have u : extendSet G v Y ⊆ X := subset_union_left
  constructor
  · intro k Z z s
    rcases k Z z (s.trans u) with eq|eq
    · exact eq
    · obtain ⟨e,he⟩ := card_pos.mp (show 0<L.card by omega)
      exact (extend_off G v Y e (hl he) (s (eq.symm ▸ h he))).elim
  intro k Z z s
  let R := Z ∩ Q3798Graph.star G v
  have le : R⊆L := by
    intro e he
    rw [←lift_inter G v hl Y]
    exact mem_inter.mpr ⟨s (mem_inter.mp he).1,(mem_inter.mp he).2⟩
  have ev : Even R.card := by
    have e := (family_spec G Z).mp z v
    have q : R = Z.filter (fun i => v ∈ i.val) := by ext; simp [R,mem_star]
    rwa [q]
  by_cases p : R=∅
  · left
    apply k Z z
    intro i hi
    exact (mem_union.mp (s hi)).resolve_right fun hiL =>
      notMem_empty i (p ▸ (show i∈R from mem_inter.mpr ⟨hi,hl hiL⟩))
  have r : R=L := by
    have v1 := card_le_card le
    have v2 := card_pos.mpr (nonempty_iff_ne_empty.mpr p)
    obtain ⟨j,e⟩ := ev
    exact eq_of_subset_of_card_le le (by omega)
  have b : X \ Z ∈ family G := by
    have add : enc (X \ Z) = enc X + enc Z := by
      funext i
      by_cases iz : i∈Z
      · simp [enc,iz,(show i∈X from s iz)]; decide
      simp [enc,iz]
    rw [even_mem,add,bd_add,(even_mem G _).mp x,(even_mem G _).mp z,add_zero]
  have e := k (X \ Z) b (by
    intro i hi
    obtain ⟨a,d⟩ := mem_sdiff.mp hi
    exact (mem_union.mp a).resolve_right fun t => d (mem_inter.mp (show i∈R from r.symm ▸ t)).1)
  exact Or.inr (Subset.antisymm s (sdiff_eq_empty_iff_subset.mp e))

lemma lift_tour [Nontrivial I] [Nonempty (Out v)] {L : Finset G.edgeSet}
    (hl : L ⊆ Q3798Graph.star G v) (c : L.card=2) (Y : Finset (drop G v).edgeSet)
    (x : liftY G v L Y ∈ family G) :
    tour (graph G (liftY G v L Y)) ↔ (graph (drop G v) Y).IsTree := by
  have t := Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Out v))
  have e : Fintype.card (Out v)=Fintype.card I-1 := noVertex v
  have a : (liftY G v L Y).card=Y.card+2 := by
    rw [liftY,card_union_of_disjoint ((lift_out G v Y).mono_right hl),extendSet,
      card_image_of_injective _ (back_inj G v),c]
  rw [tour_iff,trees,cycleLift G v hl c Y x,a,and_iff_right x]
  exact and_congr_right fun _ => by omega

lemma lift_parts [Nontrivial I] [Nonempty (Out v)] (reg : G.IsRegularOfDegree 4)
    {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v) (c : L.card=2)
    (Y : Finset (drop G v).edgeSet) :
    liftY G v L Y ∈ parts G tour ↔ Y ∈ parts (drop G v) SimpleGraph.IsTree ∧
    bd (drop G v) (enc Y) = (fun i : Out v => bd G (enc L) i.val) := by
  rw [←lift_bd G v hl c Y]
  by_cases h : liftY G v L Y∈family G
  · have hc := (complement_even G reg _).mpr h
    rw [lift_comp G v hl] at hc
    have cs : (Q3798Graph.star G v \ L).card=2 := by
      rw [card_sdiff_of_subset hl,card_star,reg.degree_eq,c]
    rw [and_iff_left h,parts_mem,parts_mem,lift_comp G v hl,
      lift_tour G v hl c Y h,lift_tour G v sdiff_subset cs _ hc]
  exact iff_of_false (fun e => h (tour_mem G _ e)) (fun e => h e.2)

lemma lift_cover {L : Finset G.edgeSet} {X : Finset G.edgeSet}
    (e : X ∩ Q3798Graph.star G v=L) : ∃ Y,liftY G v L Y=X := by
  obtain ⟨Y,t⟩ := extend_range G v (X \ Q3798Graph.star G v)
    (fun i hi k => (mem_sdiff.mp k).2 hi)
  refine ⟨Y,?_⟩
  rw [liftY,t,←e]
  ext
  simp
  tauto

lemma lift_avoid {L : Finset G.edgeSet} (hl : L ⊆ Q3798Graph.star G v)
    (Y A : Finset (drop G v).edgeSet) :
    liftY G v L Y ⊆ (extendSet G v A)ᶜ ↔ Y⊆Aᶜ := by
  constructor
  · intro h e he
    exact mem_compl.mpr fun ha => mem_compl.mp (h ((lift_back G v hl Y e).mpr he))
      (mem_image_of_mem _ ha)
  · intro h e he
    apply mem_compl.mpr
    intro a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    exact mem_compl.mp (h ((lift_back G v hl Y j).mp he)) hj
end
end Q3798Join

open Q3798Graph Q3798Fourier Finset in
open scoped Classical in
theorem quartic_star_turn_forest_formula {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (n : 5≤Fintype.card I) (v : I)
    (L : Finset G.edgeSet) (hl : L ⊆ Q3798Graph.star G v) (c : L.card=2)
    (A : Finset (drop G v).edgeSet) :
    let D := drop G v
    let r := fun i : Out v => bd G (enc L) i.val
    (∑ X ∈ parts G tour, if X∩Q3798Graph.star G v=L ∧ X⊆(extendSet G v A)ᶜ
      then (1:F) else 0) =
    ∑ C ∈ family D, if Q3798.cnt (family D) (C \ A)=1 ∧ Q3798.cnt (family D) (Cᶜ \ A)=1 ∧
      (∃ P : Finset D.edgeSet, P⊆Cᶜ \ A ∧ bd D (enc P)=r) then (1:F) else 0 := by
  open Q3798Join in
    intro D r
    haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have co : Fintype.card (Out v)=Fintype.card I-1 := noVertex v
    haveI : Nonempty (Out v) := Fintype.card_pos_iff.mp (by omega)
    rw [←tree_partition_forest_pins D (drop_size G reg v n) A r,←sum_filter,←sum_filter]
    symm
    apply sum_bij (fun Y _ => liftY G v L Y)
    · intro Y hY
      obtain ⟨hy,a,b⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨(lift_parts G v reg hl c Y).mpr ⟨hy,b⟩,
        lift_inter G v hl Y,(lift_avoid G v hl Y A).mpr a⟩
    · intro Y _ Z _ e
      ext i
      rw [←lift_back G v hl Y,←lift_back G v hl Z,e]
    · intro X hX
      obtain ⟨hx,a,b⟩ := mem_filter.mp hX
      obtain ⟨Y,rfl⟩ := lift_cover G v a
      obtain ⟨h,t⟩ := (lift_parts G v reg hl c Y).mp hx
      exact ⟨Y,mem_filter.mpr ⟨h,(lift_avoid G v hl Y A).mp b,t⟩,rfl⟩
    · intros; rfl
