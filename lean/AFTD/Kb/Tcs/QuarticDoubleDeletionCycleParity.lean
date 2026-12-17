import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# quartic_double_deletion_cycle_parity

Topic: graphs   Node: 78f54fafe9e3

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Count compatible pairs after deleting v. Use the binary two-site cancellation to remove terms of degree two at w. Each surviving split has exactly two even masks on the first side and only the empty one on the other. Connectivity and the edge budget force a tree opposite a Hamilton cycle missing precisely w.

Let G be a finite connected simple quartic graph on at least five vertices and v,w any two distinct vertices. Write D=G−v. The number of unordered two-tree partitions of D is congruent modulo four to twice the number of Hamilton cycles on D−w whose unused edges in D form a spanning tree on D. In particular residue two guarantees an odd number of such cycles for every pair.
-/

open Finset
set_option maxHeartbeats 4600000
set_option maxRecDepth 3600
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (v : I)

lemma extend_degree (X : Finset (drop G v).edgeSet) (i : Out v) :
    (graph G (extendSet G v X)).degree i.val = (graph (drop G v) X).degree i := by
  rw [graph_degree,graph_degree]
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

lemma extend_count (X : Finset (drop G v).edgeSet) :
    Q3798.cnt (family G) (extendSet G v X)=Q3798.cnt (family (drop G v)) X := by
  unfold Q3798.cnt
  symm
  apply card_bij (fun Y _ => extendSet G v Y)
  · intro Y h
    exact mem_filter.mpr ⟨(extend_cycle _ _ _).mpr (mem_filter.mp h).1,
      image_mono (back G v) (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => extend_inj G v h
  intro Y h
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨Z,rfl⟩ := extend_range G v Y (fun e he k => extend_off G v X e he (b k))
  refine ⟨Z,mem_filter.mpr ⟨(extend_cycle _ _ _).mp a,?_⟩,rfl⟩
  intro e he
  obtain ⟨f,hf,k⟩ := mem_image.mp (b (mem_image_of_mem _ he))
  rwa [←back_inj G v k]

lemma cnt_power (X : Finset G.edgeSet) : ∃ d : ℕ, Q3798.cnt (family G) X=2^d := by
  let f (x : space G) : G.edgeSet → F := fun i => if i∈X then 0 else x.val i
  have ad (x y) : f (x+y)=f x+f y := by
    funext i
    by_cases h : i∈X <;> simp [f,h]
  obtain ⟨d,k,_⟩ := Q3798Plane.kernel_size f ad
  have e (x : space G) : f x=0 ↔ dec x.val ⊆ X := by
    constructor
    · intro h i hi
      by_contra t
      have a := congrFun h i
      have b := (mem_filter.mp hi).2
      simp [f,t,b] at a
    intro h
    funext i
    by_cases a : i∈X
    · simp [f,a]
    have ne : i∉dec x.val := fun k => a (h k)
    rw [←enc_zero,enc_dec] at ne
    simp [f,a,ne]
  simp_rw [e] at k
  rw [space_sum G (fun Y => if Y ⊆ X then (1:ℕ) else 0),sum_boole,Nat.cast_id] at k
  exact ⟨d,k⟩

lemma cnt_two (X : Finset G.edgeSet) (h : Q3798.cnt (family G) X=2) [Nonempty I] :
    X.card ≤ Fintype.card I := by
  have e := quartic_incidence_connectivity_count G X
  rw [h] at e
  have q := Nat.mul_le_mul_right (2^X.card) (labels_size G X).1
  rw [←e] at q
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_left q (by decide : 0<2))

lemma tour_iff [Nontrivial I] (X : Finset G.edgeSet) :
    tour (graph G X) ↔ X∈family G ∧ Q3798.cnt (family G) X=2 ∧ X.card=Fintype.card I := by
  have e := quartic_incidence_connectivity_count G X
  have s := zero_count G X
  simp_rw [←graph_degree G X] at s
  constructor
  · rintro ⟨c,r⟩
    have a : X.card=Fintype.card I := by
      simp_rw [r.degree_eq] at s
      simp at s
      omega
    rw [(labels_size G X).2.mpr c,a] at e
    refine ⟨(family_spec _ _).mpr ?_,Nat.eq_of_mul_eq_mul_right (by positivity) e,a⟩
    intro i
    rw [←graph_degree G,r.degree_eq]
    decide
  rintro ⟨a,b,t⟩
  rw [b,t] at e
  have c := (labels_size G X).2.mp (Nat.eq_of_mul_eq_mul_right (by positivity) e.symm)
  refine ⟨c,fun i => ?_⟩
  have u (j) : 2 ≤ (graph G X).degree j := by
    have r := c.preconnected.degree_pos_of_nontrivial j
    have y := (family_spec G _).mp a j
    rw [←graph_degree G] at y
    obtain ⟨k,hk⟩ := y
    omega
  by_contra ne
  have lt : (∑ _ : I, (2:ℕ)) < ∑ j, (graph G X).degree j :=
    sum_lt_sum (fun j _ => u j) ⟨i,mem_univ _,lt_of_le_of_ne (u i) (Ne.symm ne)⟩
  rw [s,t,sum_const,card_univ,smul_eq_mul] at lt
  omega

lemma deg_both (X : Finset G.edgeSet) (i : I) :
    (graph G X).degree i+(graph G Xᶜ).degree i=G.degree i := by
  have e (Y : Finset G.edgeSet) : (graph G Y).degree i=((star G i).filter fun p => p∈Y).card := by
    rw [graph_degree]
    congr 1
    ext;simp [mem_star,and_comm]
  rw [e,e]
  simp only [mem_compl,card_filter_add_card_filter_not,card_star]

lemma extend_zero (X : Finset (drop G v).edgeSet) :
    (graph G (extendSet G v X)).degree v=0 := by
  rw [graph_degree,card_eq_zero,eq_empty_iff_forall_notMem]
  intro e he
  exact extend_off G v X e ((mem_star _ _ _).mpr (mem_filter.mp he).2) (mem_filter.mp he).1

lemma split_condition (n : 4≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I) (bound : G.degree v≤4)
    (X : Finset G.edgeSet) (h : X∈family G)
    (a : Q3798.cnt (family G) X=2) (b : Q3798.cnt (family G) Xᶜ=1)
    (d : (graph G X).degree v≠2) :
    (graph G X).degree v=0 ∧ X.card+1=Fintype.card I ∧ (graph G Xᶜ).IsTree := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have bud := budget G Xᶜ b
  have cnt := cnt_two G X a
  have sc := card_add_card_compl X
  have k : X.card≠Fintype.card I := fun k =>
    d (((tour_iff G X).mpr ⟨h,a,k⟩).2.degree_eq _)
  have t := (trees G Xᶜ).mpr ⟨b,by omega⟩
  refine ⟨?_,by omega,t⟩
  have p := t.connected.preconnected.degree_pos_of_nontrivial v
  have r := deg_both G X v
  have q := (family_spec G X).mp h v
  rw [←graph_degree] at q
  obtain ⟨k,hk⟩ := q
  omega

def survives (X : Finset G.edgeSet) :=
  (graph G X).degree v≠2 ∧ Q3798.cnt (family G) X=2 ∧ Q3798.cnt (family G) Xᶜ=1

def choices :=
  univ.filter fun Y : Finset (drop G v).edgeSet =>
    tour (graph (drop G v) Y) ∧ (graph G (extendSet G v Y)ᶜ).IsTree

lemma cycle_count (n : 4≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I) (bound : G.degree v≤4) :
    ((family G).filter (survives G v)).card=(choices G v).card := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial (Out v) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [noVertex];omega)
  symm
  apply card_bij (fun Y _ => extendSet G v Y)
  · intro Y h
    obtain ⟨t,e⟩ := (mem_filter.mp h).2
    obtain ⟨a,b,k⟩ := (tour_iff _ _).mp t
    exact mem_filter.mpr ⟨(extend_cycle G v Y).mpr a,by
      exact ⟨by rw [extend_zero];decide,(extend_count _ _ _).trans b,((trees _ _).mp e).1⟩⟩
  · exact fun _ _ _ _ h => extend_inj _ _ h
  intro X h
  obtain ⟨hX,d,a,b⟩ := mem_filter.mp h
  obtain ⟨z,k,t⟩ := split_condition G v n size bound X hX a b d
  have off (e) (he : e∈star G v) : e∉X := by
    intro hx
    rw [graph_degree] at z
    exact (Nat.ne_of_gt (card_pos.mpr ⟨e,mem_filter.mpr ⟨hx,(mem_star G _ _).mp he⟩⟩)) z
  obtain ⟨Y,rfl⟩ := extend_range G v X off
  rw [extend_count] at a
  rw [extendSet,card_image_of_injective _ (back_inj G v)] at k
  exact ⟨Y,mem_filter.mpr ⟨mem_univ _,(tour_iff _ _).mpr
    ⟨(extend_cycle _ _ _).mp hX,a,by rw [noVertex];omega⟩,t⟩,rfl⟩

abbrev Z4 := ZMod 4

lemma weight (n : 4≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (X : Finset G.edgeSet) (h : X∈family G) :
    (if (graph G X).degree v≠2 then ((both G X).card:Z4) else 0) =
      if survives G v X then 2 else 0 := by
  by_cases z : X=∅
  · subst X
    have one : Q3798.cnt (family G) ∅=1 := by
      unfold Q3798.cnt
      rw [card_eq_one]
      exact ⟨∅,by ext;simp;grind⟩
    have l : Q3798.cnt (family G) univ=2^Module.finrank F (space G) := by
      rw [←Q3798Fourier.count,Q3798.cnt,filter_true_of_mem (fun x _ => subset_univ x)]
      simpa using (space_sum G (fun _ => (1:ℕ))).symm
    have k := space_dim G size n
    have a : ((Q3798.cnt (family G) univ:ℕ):Z4)=0 := by
      rw [l,Nat.cast_pow,Nat.cast_ofNat,show Module.finrank F (space G)=2+(Module.finrank F (space G)-2) by omega,
        pow_add,show (2:Z4)^2=0 by decide,zero_mul]
    simp [both_count,one,survives,a]
  obtain ⟨i,ai⟩ := cnt_power G X
  obtain ⟨j,bj⟩ := cnt_power G Xᶜ
  have pos : 0 < i := by
    by_contra! t
    rw [show i=0 by omega,pow_zero] at ai
    obtain ⟨Y,hY⟩ := card_eq_one.mp ai
    have hx : X=Y := mem_singleton.mp (by rw [←hY];exact mem_filter.mpr ⟨h,Subset.rfl⟩)
    have empty : (∅ : Finset G.edgeSet)∈family G := by
      simp [even_mem,bd,enc,funext_iff]
    have he : (∅ : Finset G.edgeSet)=Y := mem_singleton.mp (by rw [←hY];exact mem_filter.mpr ⟨empty,empty_subset X⟩)
    exact z (hx.trans he.symm)
  rw [both_count,ai,bj,←pow_add,Nat.cast_pow,Nat.cast_ofNat,survives,ai,bj]
  by_cases e : 2 ≤ i+j
  · have no : ¬(2^i=(2:ℕ) ∧ 2^j=(1:ℕ)) := by
      rintro ⟨a,b⟩
      have k : i=1 := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) (a.trans (pow_one _).symm)
      have m : j=0 := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) (b.trans (pow_zero _).symm)
      omega
    rw [show i+j=2+(i+j-2) by omega,pow_add,show (2:Z4)^2=0 by decide,zero_mul]
    rw [if_neg (show ¬ ((graph G X).degree v≠2 ∧ 2^i=(2:ℕ) ∧ 2^j=(1:ℕ)) from fun h => no h.2),ite_self]
  rw [show i=1 by omega,show j=0 by omega]
  simp


lemma w_bound (reg : G.IsRegularOfDegree 4) (w : Out v) : (drop G v).degree w≤4 := by
  rw [←reg.degree_eq w.val,←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree]
  have a : ((drop G v).neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.val := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_neighborFinset]
    rw [mem_neighborFinset] at hj
    exact hj
  have q := card_le_card a
  rwa [card_image_of_injective _ Subtype.val_injective] at q

lemma skip (reg : G.IsRegularOfDegree 4) (hc : G.Connected) (w : Out v)
    (n : 5≤Fintype.card I) :
    (∑ X ∈ family (drop G v), if (graph (drop G v) X).degree w=2 then
      ((both (drop G v) X).card:Z4) else 0)=0 := by
  have hs : (star G v).Nonempty := card_pos.mp (by rw [card_star,reg.degree_eq];decide)
  obtain ⟨p,hp⟩ := hs
  let C := coding G reg p hc
  let f (X Y : Finset G.edgeSet) : Z4 := if X∩Y∈family G then 1 else 0
  let g (X : Finset G.edgeSet) : Z4 :=
    ∑ y : pinned G p, if C.X y v=0 then f X (dec y.val) else 0
  have u (x : pinned G p) : Q3798Plane.bucket C v x=g (dec x.val) := by
    unfold g Q3798Plane.bucket
    refine sum_congr rfl fun y _ => ?_
    simp only [f,C,compat_dec,ite_and]
  have e := Q3798Plane.avoid C n v w.val
  have localEq (x : pinned G p) :
      (if C.X x v=0 ∧ C.X x w.val≠0 then Q3798Plane.bucket C v x else 0) =
        if C.X x v=0 then (if (graph G (dec x.val)).degree w.val=2 then g (dec x.val) else 0) else 0 := by
    simp only [u,ite_and,show (C.X x w.val≠0) ↔ (graph G (dec x.val)).degree w.val=2 from
      full_degree G reg _ (pin_bd G p x) w.val]
  rw [sum_congr rfl (fun x _ => localEq x),
    on_drop G reg p hc v hp (fun X => if (graph G X).degree w.val=2 then g X else 0)] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun X _ => ?_
  rw [extend_degree]
  by_cases d : (graph (drop G v) X).degree w=2
  · rw [if_pos d,if_pos d]
    unfold g
    rw [on_drop G reg p hc v hp (f _)]
    simp only [f,extend_inter,sum_boole,both]
  simp [d]

lemma count_double (reg : G.IsRegularOfDegree 4) (hc : G.Connected) (w : Out v)
    (n : 5≤Fintype.card I) :
    (Nat.card (unord (drop G v) SimpleGraph.IsTree) : Z4) =
      ((2*(choices (drop G v) w).card:ℕ):Z4) := by
  let D := drop G v
  have m : 4≤Fintype.card (Out v) := by rw [noVertex];omega
  have size := drop_size G reg v n
  have b := w_bound G v reg w
  rw [quartic_tree_intersection_count D m size (odd_drop G reg v),
    ←cycle_count D w m size b,Nat.cast_mul,Nat.cast_ofNat]
  have a := skip G v reg hc w n
  change (∑ X ∈ family D, if (graph D X).degree w=2 then ((both D X).card:Z4) else 0)=0 at a
  conv_rhs => rw [←add_zero (2*_),←a,←sum_boole,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun X h => ?_
  rw [sum_boole]
  change ((both D X).card:Z4)=_
  have t := weight D w m size X h
  rw [mul_ite,mul_one,mul_zero,←t]
  by_cases e : (graph D X).degree w=2 <;> simp [e]

end
end Q3798Graph

open scoped Classical in
theorem quartic_double_deletion_cycle_parity {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (v : I) (w : {i : I // i ≠ v}) (n : 5≤Fintype.card I) :
    let D := Q3798Graph.drop G v
    let R := Q3798Graph.drop D w
    let N := (Finset.univ.filter fun Y : Finset R.edgeSet =>
      Q3798Graph.tour (Q3798Graph.graph R Y) ∧
      (Q3798Graph.graph D (Q3798Graph.extendSet D w Y)ᶜ).IsTree).card
    Nat.card (Q3798Graph.unord D SimpleGraph.IsTree) % 4 = (2*N) % 4 := by
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (Q3798Graph.count_double G v reg hc w n)
