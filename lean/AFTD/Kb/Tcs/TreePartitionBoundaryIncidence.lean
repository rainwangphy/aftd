import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticBoundaryMomentExchange
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# tree_partition_boundary_incidence

Topic: graphs   Node: e2aaf272fa99

Provenance: original. Related work: OP-3798, proposed here in campaign IN-2298. Compare https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html Theorem 5 on parity for fixed degrees and arXiv:2304.05299 Theorem 5.17 on tree partitions. Apply the binary moment exchange identity to the boundary and intersection boundary and the coordinate of f. Factor each row into two counts of prescribed boundaries on complementary edge sets. Only a first side with exactly two even subsets opposite a forest survives the subtraction modulo four. The edge budget and orthogonality of cut characters show that it contributes twice exactly when its unique isolated vertex belongs to r.

Let G be any finite simple graph with d at least four vertices and exactly 2d−2 edges. Fix an edge f and an even set of vertices specified by its characteristic vector r over the binary field. The number modulo two of subsets X of the edges containing f such that both X and its complement are spanning trees and the odd-degree set of X is r equals the following sum modulo two. For each vertex i in r count all even edge sets X containing f with no incident edge at i, having exactly two even subsets including the empty one, and whose complement is a spanning tree. Sum these counts over all such i. Even means that every vertex degree is even, and each graph has the original vertex set. Here bd G (enc X) is the odd-degree vector, family G consists of the even edge sets, graph G X is the spanning subgraph with edge set X and Q3798.cnt (family G) X counts the elements of family G contained in X.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3800
namespace Q3798Moment
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

def fiber (X : Finset G.edgeSet) (r : I → F) :=
  X.powerset.filter fun A => bd G (enc A)=r

lemma fiber_zero (X : Finset G.edgeSet) :
    (fiber G X 0).card=Q3798.cnt (family G) X := by
  unfold Q3798.cnt
  congr 1
  ext; simp [fiber,even_mem,and_comm]

lemma fiber_cases (X : Finset G.edgeSet) (r : I → F) :
    (fiber G X r).card=0 ∨ (fiber G X r).card=Q3798.cnt (family G) X := by
  by_cases e : (fiber G X r).card=0
  · exact Or.inl e
  right
  obtain ⟨Y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  have ⟨sy,by'⟩ := mem_filter.mp hy
  rw [mem_powerset] at sy
  let swap (A : Finset G.edgeSet) := dec (enc A+enc Y)
  have sub (A : Finset G.edgeSet) (s : A⊆X) : swap A ⊆ X := by
    intro t ht
    by_contra hn
    have a : t∉A := fun h => hn (s h)
    have b : t∉Y := fun h => hn (sy h)
    have eq : (enc A + enc Y) t=1 := (mem_filter.mp ht).2
    simp [enc,a,b] at eq
  have inv (A : Finset G.edgeSet) : swap (swap A)=A := by
    simp only [swap,enc_dec,add_assoc,dbl,add_zero,dec_enc]
  rw [←fiber_zero]
  apply card_bij (fun A _ => swap A)
  · intro A ha
    simp only [fiber,mem_filter,mem_powerset] at ha ⊢
    refine ⟨sub A ha.1,?_⟩
    simp only [swap,enc_dec,bd_add,by',ha.2,dbl]
  · exact fun _ _ _ _ h => Function.LeftInverse.injective inv h
  intro A ha
  simp only [fiber,mem_filter,mem_powerset] at ha
  refine ⟨swap A,mem_filter.mpr ⟨mem_powerset.mpr (sub A ha.1),?_⟩,inv A⟩
  simp only [swap,enc_dec,bd_add,by',ha.2,zero_add]

lemma reachable (X : Finset G.edgeSet) (r : I → F)
    (cond : ∀ b∈labels G X, ∑ i,b i*r i=0) :
    (fiber G X r).card=Q3798.cnt (family G) X := by
  have orth (A : Finset G.edgeSet) :
      (∑ b : I → F, Q3798Fourier.sign (∑ e∈A, cut G b e) * Q3798Fourier.sign (∑ i,b i*r i)) =
      if bd G (enc A)=r then (2:ℤ)^Fintype.card I else 0 := by
    have f (a b : F) : Q3798Fourier.sign a * Q3798Fourier.sign b =
        Q3798Fourier.sign (a+b) := by decide +revert
    simp_rw [f,←pair,←sum_add_distrib,←mul_add]
    rw [ortho (fun b : I → F => ∑ i, b i*(bd G (enc A) i+r i)) (by
      intro x y;simp [add_mul,sum_add_distrib])]
    have e : (∀ b : I → F, ∑ i, b i*(bd G (enc A) i+r i)=0) ↔ bd G (enc A)=r := by
      constructor
      · intro h
        ext i
        apply (by decide : ∀ a b:F, a+b=0 → a=b) _ _
        simpa using h (fun j => if j=i then 1 else 0)
      intro h b
      simp [h,dbl]
    simp [e]
  have q := sum_comm (s:=X.powerset) (t:=univ)
    (f:=fun A (b : I → F) => Q3798Fourier.sign (∑ e ∈ A, cut G b e)*Q3798Fourier.sign (∑ i,b i*r i))
  simp_rw [orth,←sum_mul,ortho_cut] at q
  have h (b : I → F) :
      (if b∈labels G X then (2:ℤ)^X.card else 0)*Q3798Fourier.sign (∑ i,b i*r i)=
      if b∈labels G X then (2:ℤ)^X.card else 0 := by
    by_cases hb : b∈labels G X
    · simp [cond b hb,Q3798Fourier.sign]
    simp [hb]
  simp_rw [h] at q
  rw [←sum_filter,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at q
  have z : (fiber G X r).card*2^Fintype.card I=(labels G X).card*2^X.card := by
    unfold fiber
    exact_mod_cast q
  rw [←quartic_incidence_connectivity_count G X] at z
  exact Nat.eq_of_mul_eq_mul_right (by positivity) z

lemma reach_full (X : Finset G.edgeSet) (r : I → F) (rs : ∑ i,r i=0)
    (t : (graph G X).Connected) :
    (fiber G X r).card=Q3798.cnt (family G) X := by
  obtain ⟨j⟩ := t.nonempty
  apply reachable
  intro b hb
  have adj := (labels_mem G X b).mp hb
  have eq (i : I) : b i=b j := by
    obtain ⟨p⟩ := t i j
    have walk {a d} (p : (graph G X).Walk a d) : b a=b d := by
      induction p with
      | nil => rfl
      | cons e _ ih => exact (adj _ _ e).trans ih
    exact walk p
  calc
    _ = ∑ i,b j*r i := sum_congr rfl fun i _ => by rw [eq i]
    _ = 0 := by rw [←mul_sum,rs,mul_zero]

lemma zero_site (X : Finset G.edgeSet) (i : I) (z : (graph G X).degree i=0) :
    ∀ e∈X, i∉e.val := by
  rw [graph_degree] at z
  exact fun e he hi => (Nat.ne_of_gt (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hi⟩⟩)) z

lemma four_labels (X : Finset G.edgeSet) (h : (labels G X).card=4)
    (i j : I) (ne : i≠j) (z : (graph G X).degree i=0) :
    ∀ b∈labels G X, ∀ k, k ≠ i → b k=b j := by
  let f (p : F × F) (v : I) := if v=i then p.1 else p.2
  have inj : Function.Injective f := by
    intro a b e
    exact Prod.ext (by simpa [f] using congrFun e i) (by simpa [f,Ne.symm ne] using congrFun e j)
  have sub : univ.image f ⊆ labels G X := by
    intro b hb
    obtain ⟨p,_,rfl⟩ := mem_image.mp hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro e he
    obtain ⟨u,v,t,_,_⟩ := ends G e
    have a := zero_site G X i z e he
    rw [t,Sym2.mem_iff,not_or] at a
    rw [cut_val G _ _ t]
    simp [f,Ne.symm a.1,Ne.symm a.2,dbl]
  have same : univ.image f = labels G X := eq_of_subset_of_card_le sub (by
    rw [h,card_image_of_injective _ inj,card_univ,Fintype.card_prod,ZMod.card])
  intro b hb k hk
  rw [←same] at hb
  obtain ⟨p,_,rfl⟩ := mem_image.mp hb
  simp [f,hk,Ne.symm ne]

end
end Q3798Moment

namespace Q3798Moment
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma unique_miss (n : 4≤Fintype.card I)
    (X : Finset G.edgeSet) (a : Q3798.cnt (family G) X=2) (h : X∈family G)
    (c : X.card+1=Fintype.card I) :
    ∃ i, (graph G X).degree i=0 ∧ (labels G X).card=4 ∧
      ∀ j, (graph G X).degree j=0 → i=j := by
  have count : (labels G X).card=4 := by
    have e := quartic_incidence_connectivity_count G X
    rw [a,←c,pow_succ',←mul_assoc] at e
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) e).symm
  have ex : ∃ i, (graph G X).degree i=0 := by
    by_contra! ne
    have bound (i) : 2 ≤ (graph G X).degree i := by
      have z := ne i
      have t := (family_spec G X).mp h i
      rw [←graph_degree] at t
      obtain ⟨k,hk⟩ := t
      omega
    have s := sum_le_sum (s:=univ) (fun i _ => bound i)
    have eq := zero_count G X
    simp_rw [←graph_degree G X] at eq
    rw [eq,sum_const,card_univ,smul_eq_mul] at s
    omega
  obtain ⟨i,z⟩ := ex
  refine ⟨i,z,count,?_⟩
  intro j zj
  by_contra ne
  have exk : ∃ k : I, k≠i ∧ k≠j := by
    by_contra! no
    have k : univ ⊆ ({i,j} : Finset I) := by
      intro u _
      rcases eq_or_ne u i with a|a
      · simp [a]
      simp [no u a]
    have m := card_le_card k
    rw [card_univ,card_pair ne] at m
    omega
  obtain ⟨k,ki,kj⟩ := exk
  let b : I → F := fun v => if v=j then 1 else 0
  have hb : b∈labels G X := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro e he
    obtain ⟨u,v,t,_,_⟩ := ends G e
    have y := zero_site G X j zj e he
    rw [t,Sym2.mem_iff,not_or] at y
    rw [cut_val G _ _ t]
    simp [b,Ne.symm y.1,Ne.symm y.2]
  have d := four_labels G X count i j ne z b hb k ki
  simp [b,kj] at d

lemma miss_fiber (X : Finset G.edgeSet) (r : I → F) (rs : ∑ i,r i=0)
    (h : (labels G X).card=4) (i : I) (z : (graph G X).degree i=0)
    (n : 4≤Fintype.card I) :
    (fiber G X r).card = if r i=0 then Q3798.cnt (family G) X else 0 := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,ji⟩ := exists_ne i
  split
  · next ri =>
    apply reachable
    intro b hb
    calc
      _ = ∑ k,b j*r k := by
        refine sum_congr rfl fun k _ => ?_
        rcases eq_or_ne k i with rfl|ki
        · simp [ri]
        rw [four_labels G X h i j (Ne.symm ji) z b hb k ki]
      _ = 0 := by rw [←mul_sum,rs,mul_zero]
  next ri =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro A ha
    obtain ⟨sa,d⟩ := mem_filter.mp ha
    rw [mem_powerset] at sa
    apply ri
    rw [←d,bd_count,show A.filter (fun e => i∈e.val)=∅ from eq_empty_iff_forall_notMem.mpr (by
      intro e he
      exact zero_site G X i z e (sa (mem_filter.mp he).1) (mem_filter.mp he).2)]
    simp

def defect (X : Finset G.edgeSet) (i : I) :=
  Q3798.cnt (family G) X=2 ∧ (graph G Xᶜ).IsTree ∧ (graph G X).degree i=0

lemma single (n : 4≤Fintype.card I) (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (X : Finset G.edgeSet) (a : Q3798.cnt (family G) X=2) (b : Q3798.cnt (family G) Xᶜ=1)
    (h : X∈family G) (r : I → F) (rs : ∑ i,r i=0) :
    ((Q3798.cnt (family G) X : Z4) - (fiber G X r).card)*(fiber G Xᶜ r).card =
      ∑ i, if defect G X i ∧ r i=1 then (2:Z4) else 0 := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have l := budget G Xᶜ b
  have t := cnt_two G X a
  have s := card_add_card_compl X
  by_cases u : X.card=Fintype.card I
  · have k := (tour_iff G X).mpr ⟨h,a,u⟩
    have m (i) : ¬defect G X i := fun y => by
      have d := y.2.2
      rw [k.2.degree_eq] at d
      contradiction
    simp [reach_full G X r rs k.1,m]
  have tree := (trees G Xᶜ).mpr ⟨b,by omega⟩
  obtain ⟨i,z,four,unique⟩ := unique_miss G n X a h (by omega)
  rw [reach_full G Xᶜ r rs tree.connected,miss_fiber G X r rs four i z n,b,a,
    sum_eq_single_of_mem i (mem_univ _)]
  · rcases (by decide : ∀ c:F,c=0 ∨ c=1) (r i) with d|d <;>
      simp [defect,tree,a,z,d]
  intro j _ ji
  have k : ¬defect G X j := fun q => ji (unique j q.2.2).symm
  simp [k]

lemma one_term (n : 4≤Fintype.card I) (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (X : Finset G.edgeSet) (h : X∈family G) (ne : X≠∅) (r : I → F) (rs : ∑ i,r i=0) :
    ((Q3798.cnt (family G) X : Z4) - (fiber G X r).card)*(fiber G Xᶜ r).card =
      ∑ i, if defect G X i ∧ r i=1 then (2:Z4) else 0 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,ai⟩ := cnt_power G X
  obtain ⟨j,bj⟩ := cnt_power G Xᶜ
  have pos : 0 < i := by
    by_contra! t
    rw [show i=0 by omega,pow_zero] at ai
    obtain ⟨Y,hY⟩ := card_eq_one.mp ai
    have hx : X=Y := mem_singleton.mp (by rw [←hY];exact mem_filter.mpr ⟨h,Subset.rfl⟩)
    have empty : (∅ : Finset G.edgeSet)∈family G := by simp [even_mem,bd,enc,funext_iff]
    have he : (∅ : Finset G.edgeSet)=Y := mem_singleton.mp (by rw [←hY];exact mem_filter.mpr ⟨empty,empty_subset X⟩)
    exact ne (hx.trans he.symm)
  by_cases e : 2 ≤ i+j
  · have small : (Q3798.cnt (family G) X:Z4)*Q3798.cnt (family G) Xᶜ=0 := by
      rw [ai,bj,←Nat.cast_mul,←pow_add,show i+j=2+(i+j-2) by omega,pow_add,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show (2:Z4)^2=0 by decide,zero_mul]
    have no (k) : ¬defect G X k := by
      rintro ⟨a,b,_⟩
      rw [a,((trees G _).mp b).1] at small
      exact absurd small (by decide)
    simp only [no,false_and,ite_false,sum_const_zero]
    rcases fiber_cases G X r with g|g <;> rcases fiber_cases G Xᶜ r with f|f <;>
      simp only [g,f,Nat.cast_zero,sub_self,sub_zero,mul_zero,zero_mul,small]
  rw [show i=1 by omega,pow_one] at ai
  rw [show j=0 by omega,pow_zero] at bj
  exact single G n size X ai bj h r rs

end
end Q3798Moment
open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3600
namespace Q3798Moment
open Q3798Graph Q3798Fourier Q3798Sums
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

def prodBd (x y : G.edgeSet → F) : I → F := bd G (x*y)

lemma row_eq (X : Finset G.edgeSet) (s t : I → F) :
    row (bd G) (prodBd G) (enc X) s t =
      ((fiber G X t).card : Z4)*(fiber G Xᶜ (s+t)).card := by
  have q (Y : Finset G.edgeSet) : (X∩Y)∪(Xᶜ∩Y)=Y := by ext;simp;tauto
  let h := fun Y : Finset G.edgeSet => bd G (enc Y)=s ∧ bd G (enc (X∩Y))=t
  have split (Y : Finset G.edgeSet) :
      h Y ↔ bd G (enc (X∩Y))=t ∧ bd G (enc (Xᶜ∩Y))=s+t := by
    have eq : enc (Xᶜ∩Y)=enc Y + enc (X∩Y) := by
      funext i
      by_cases a : i∈X <;> by_cases b : i∈Y <;> simp [enc,a,b] <;> decide
    simp only [h,eq,bd_add]
    exact ⟨fun ⟨a,b⟩ => ⟨b,by rw [a,b]⟩,fun ⟨a,b⟩ => ⟨by rw [a] at b;exact add_right_cancel b,a⟩⟩
  let eqv : Finset G.edgeSet ≃ (G.edgeSet → F) :=
    ⟨enc,dec,dec_enc,enc_dec⟩
  have eq : row (bd G) (prodBd G) (enc X) s t =
      ((univ.filter h).card : Z4) := by
    unfold row
    rw [←Equiv.sum_comp eqv,←sum_boole]
    refine sum_congr rfl fun Y _ => ?_
    change (if bd G (enc Y)=s ∧ bd G (enc X * enc Y)=t then (1:Z4) else 0) =
      (if h Y then 1 else 0)
    have d : enc X * enc Y=enc (X∩Y) := (enc_inter _ _).symm
    rw [d]
  rw [eq,←Nat.cast_mul,←card_product]
  congr 1
  apply card_bij (fun Y _ => (X∩Y,Xᶜ∩Y))
  · intro Y hY
    obtain ⟨a,b⟩ := (split Y).mp (mem_filter.mp hY).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,a⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,b⟩⟩
  · intro y _ z _ e
    rw [←q y,←q z,Prod.mk.inj e |>.1,Prod.mk.inj e |>.2]
  rintro ⟨a,b⟩ h'
  obtain ⟨ha,hb⟩ := mem_product.mp h'
  simp only [fiber,mem_filter,mem_powerset] at ha hb
  have e : X∩(a∪b)=a := by
    ext i
    have r : i∈a → i∈X := fun hi => ha.1 hi
    have t : i∈b → i∉X := fun hi => mem_compl.mp (hb.1 hi)
    simp;tauto
  have f : Xᶜ∩(a∪b)=b := by
    ext i
    have r : i∈a → i∈X := fun hi => ha.1 hi
    have t : i∈b → i∉X := fun hi => mem_compl.mp (hb.1 hi)
    simp;tauto
  exact ⟨a∪b,mem_filter.mpr ⟨mem_univ _,(split _).mpr (by rw [e,f];exact ⟨ha.2,hb.2⟩)⟩,Prod.ext e f⟩

lemma tree_row (n : 4≤Fintype.card I) (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (X : Finset G.edgeSet) :
    2*row (bd G) (prodBd G) (enc X) 0 0 =
      if (graph G X).IsTree ∧ (graph G Xᶜ).IsTree then (2:Z4) else 0 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have eq : ((graph G X).IsTree ∧ (graph G Xᶜ).IsTree) ↔
      Q3798.cnt (family G) X=1 ∧ Q3798.cnt (family G) Xᶜ=1 := by
    rw [trees,trees]
    have s := card_add_card_compl X
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun ⟨a,b⟩ => by
      have p := budget G _ a
      have q := budget G _ b
      exact ⟨⟨a,by omega⟩,⟨b,by omega⟩⟩⟩
  obtain ⟨i,ai⟩ := cnt_power G X
  obtain ⟨j,bj⟩ := cnt_power G Xᶜ
  simp only [row_eq,zero_add,fiber_zero,eq,ai,bj]
  cases i <;> cases j <;>
    simp only [pow_zero,pow_succ',Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] <;>
    simp [←mul_assoc,show (2:Z4)*2=0 by decide,show ∀ a:Z4,2*a*2=0 by decide]

end
end Q3798Moment

open Q3798Graph Q3798Fourier Q3798Moment in
open scoped Classical in
theorem tree_partition_boundary_incidence {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (n : 4≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I) (r : I → F)
    (rs : ∑ i,r i=0) (f : G.edgeSet) :
    (univ.filter fun X : Finset G.edgeSet => bd G (enc X)=r ∧ f∈X ∧
      (graph G X).IsTree ∧ (graph G Xᶜ).IsTree).card % 2 =
    (∑ i, ((family G).filter fun X => f∈X ∧ r i=1 ∧ Q3798.cnt (family G) X=2 ∧
      (graph G Xᶜ).IsTree ∧ (graph G X).degree i=0).card) % 2 := by
  classical
  let B := prodBd G
  have sym (x y) : B x y=B y x := by unfold B prodBd;rw [mul_comm]
  have bi (x y z) : B x (y+z)=B x y+B x z := by unfold B prodBd;rw [mul_add,bd_add]
  have self (x) : B x x=bd G x := by
    have a : x*x=x := funext fun e => (by decide : ∀ t:F,t*t=t) (x e)
    unfold B prodBd;rw [a]
  have big : 2*Fintype.card ((I → F) × F) ≤ Fintype.card (G.edgeSet → F) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,ZMod.card,←pow_succ,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have step := quartic_boundary_moment_exchange (bd G) B (fun x => x f) r (bd_add G)
    (fun _ _ => rfl) sym bi self big
  let eqv : Finset G.edgeSet ≃ (G.edgeSet → F) := ⟨enc,dec,dec_enc,enc_dec⟩
  rw [←Equiv.sum_comp eqv,←Equiv.sum_comp eqv] at step
  apply (show ∀ a b : ℕ, ((2:Z4)*a=(2:Z4)*b) → a%2=b%2 from by
    intro a b h
    have eq : ((2*a:ℕ):Z4)=((2*b:ℕ):Z4) := by simpa using h
    have t := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    change (2*a)%4=(2*b)%4 at t
    omega)
  rw [←sum_boole]
  refine Eq.trans ?_ (step.symm.trans ?_)
  · rw [mul_sum,mul_sum]
    refine sum_congr rfl fun X _ => ?_
    change _=2*(if bd G (enc X)=r ∧ enc X f=1 then Q3798Sums.row (bd G) (prodBd G) (enc X) 0 0 else 0)
    simp only [enc_eq,mul_ite,mul_zero,tree_row G n size]
    split_ifs <;> first | rfl | tauto
  · have extract (i : I) :
        (2:Z4)*((family G).filter fun X => f∈X ∧ r i=1 ∧ Q3798.cnt (family G) X=2 ∧
          (graph G Xᶜ).IsTree ∧ (graph G X).degree i=0).card =
        ∑ X, if bd G (enc X)=0 ∧ f∈X ∧ r i=1 ∧ defect G X i then (2:Z4) else 0 := by
      rw [←sum_boole,mul_sum]
      have z (g : Finset G.edgeSet → Z4) : (∑ X∈family G, g X) =
          ∑ X, if bd G (enc X)=0 then g X else 0 := by
        unfold family;rw [sum_filter]
      rw [z]
      refine sum_congr rfl fun X _ => ?_
      simp only [mul_ite,mul_one,mul_zero]
      by_cases hx : bd G (enc X)=0
      · rw [if_pos hx]
        exact if_congr (show (f∈X ∧ r i=1 ∧ Q3798.cnt (family G) X=2 ∧
          (graph G Xᶜ).IsTree ∧ (graph G X).degree i=0) ↔
          (bd G (enc X)=0 ∧ f∈X ∧ r i=1 ∧ defect G X i) from
          ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩) rfl rfl
      rw [if_neg hx]
      exact (if_neg (show ¬(bd G (enc X)=0 ∧ f∈X ∧ r i=1 ∧ defect G X i) from fun h => hx h.1)).symm
    conv_rhs =>
      rw [Nat.cast_sum,mul_sum]
      simp only [extract]
      rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    change (if bd G (enc X)=0 ∧ enc X f=1 then
      Q3798Sums.row (bd G) (prodBd G) (enc X) r 0 -
      Q3798Sums.row (bd G) (prodBd G) (enc X) 0 r else 0) = _
    simp only [enc_eq,row_eq,zero_add,add_zero,fiber_zero,←sub_mul]
    by_cases g : bd G (enc X)=0 ∧ f∈X
    · rw [if_pos g,one_term G n size X ((even_mem _ _).mpr g.1) (nonempty_iff_ne_empty.mp ⟨f,g.2⟩) r rs]
      refine sum_congr rfl fun i _ => ?_
      simp only [g.1,g.2,true_and,and_comm]
    rw [if_neg g]
    symm
    apply sum_eq_zero
    intro i _
    exact if_neg (fun H => g ⟨H.1,H.2.1⟩)
