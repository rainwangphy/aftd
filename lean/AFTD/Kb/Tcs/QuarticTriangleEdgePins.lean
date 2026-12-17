import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# quartic_triangle_edge_pins

Topic: graphs   Node: d46817ab04a8

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Pin the edge vw off and impose the same color on vz. Each additional local bit constraint has a compatible-pair count divisible by four by deleting a redundant alternating form. Use the bits on wu and the difference between vu and wu. Their sum gives the missing root constraint with residue two. The orbits of the three nonzero binary pair labels force an odd half-count in the prescribed slice. Compatibility then gives exactly two choices of the second word, hence a Hamilton decomposition.

In a connected simple quartic graph of order at least five with tree partition count two modulo four after deleting v, take any triangle vwu and any fourth vertex z adjacent to v. There is a Hamilton decomposition with vw and vz on one cycle, vu and wu on the other. This prescribes all three edges of the triangle as well as the extra edge.
-/

open Finset
set_option maxHeartbeats 5400000
set_option maxRecDepth 3800
namespace Q3798Pins
open Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V W : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] (C : Code I V)

def edges (P : V → Prop) :=
  ∑ x, ∑ y, if P x ∧ P y ∧ compat (C.X x) (C.X y) then 1 else (0:ℕ)

def row (a : V → F) (x : V) :=
  ∑ y, if a y=0 ∧ compat (C.X x) (C.X y) then 1 else (0:ℕ)

def slices (a p : V → F) (i j : F) :=
  ∑ x, ∑ y, if a x=0 ∧ a y=0 ∧ compat (C.X x) (C.X y) ∧ p x=i ∧ p y=j then 1 else (0:ℕ)

def outside (a p : V → F) :=
  ∑ x, if a x=0 ∧ p x≠0 then row C a x else 0

lemma orbit (a p : V → F)
    (ha : ∀ x y, a (x+y)=a x+a y) (hp : ∀ x y, p (x+y)=p x+p y) :
    2*edges C (fun x => a x=0) =
      2*edges C (fun x => a x=0 ∧ p x=0) + 3*outside C a p := by
  have s : slices C a p 0 1=slices C a p 1 0 := by
    unfold slices
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    apply if_congr _ rfl rfl
    rw [dual_compat (C.X y) (C.X x)]
    tauto
  have t : slices C a p 1 1=slices C a p 1 0 := by
    unfold slices
    refine sum_congr rfl fun x _ => ?_
    rw [←Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight,ha,hp]
    have comp : compat (C.X x) (C.X (y+x)) ↔ compat (C.X x) (C.X y) := by
      simp [compat,C.ad,det_add,det_self]
    rw [comp]
    by_cases b : a x=0 <;> by_cases c : p x=1 <;> simp [b,c]
  have u : slices C a p 0 0=edges C (fun x => a x=0 ∧ p x=0) := by
    unfold slices edges
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> first | rfl | tauto
  have m : edges C (fun x => a x=0)=
      slices C a p 0 0+slices C a p 0 1+slices C a p 1 0+slices C a p 1 1 := by
    unfold edges slices
    simp only [←sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p x) with h|h <;>
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p y) with k|k <;> simp [h,k]
  have r : outside C a p=slices C a p 1 0+slices C a p 1 1 := by
    unfold outside slices row
    rw [←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases b : a x=0
    · rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p x) with h|h
      · simp [h]
      rw [if_pos (by simp [b,h]),←sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p y) with k|k <;> simp [b,h,k]
    simp [b]
  omega

lemma three (a p q : V → F)
    (ha : ∀ x y, a (x+y)=a x+a y) (hp : ∀ x y, p (x+y)=p x+p y)
    (hq : ∀ x y, q (x+y)=q x+q y)
    (h0 : 4 ∣ edges C (fun x => a x=0))
    (h1 : 4 ∣ edges C (fun x => a x=0 ∧ p x=0))
    (h2 : 4 ∣ edges C (fun x => a x=0 ∧ q x=0))
    (h3 : edges C (fun x => a x=0 ∧ p x+q x=0)%4=2) :
    ∃ x, a x=0 ∧ p x≠0 ∧ q x=0 ∧ ¬4 ∣ row C a x := by
  have o := orbit C a p ha hp
  have l := orbit C a q ha hq
  have m := orbit C a (fun x => p x+q x) ha
    (fun x y => by rw [hp,hq,add_add_add_comm])
  let f (x) := if a x=0 ∧ p x≠0 ∧ q x=0 then row C a x else 0
  have eq : outside C a (fun x => p x+q x)+outside C a p=outside C a q+2*∑ x,f x := by
    unfold outside f
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p x) with h|h <;>
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (q x) with k|k <;>
        by_cases w : a x=0 <;> simp [w,h,k,two_mul,dbl]
  by_contra no
  have d : 4 ∣ ∑ x, f x := by
    refine dvd_sum fun x _ => ?_
    unfold f
    split
    · next h => exact Classical.byContradiction fun r => no ⟨x,h.1,h.2.1,h.2.2,r⟩
    exact dvd_zero _
  omega

lemma div_edges (f : V → W) (ad : ∀ x y, f (x+y)=f x+f y)
    (S : Finset I) (m : Module.finrank F W ≤ S.card)
    (size : S.card+3 ≤ Fintype.card I)
    (localZero : ∀ i ∈ S, ∀ x y, f x=0 → f y=0 → det (C.X x i) (C.X y i)=0) :
    4 ∣ edges C (fun x => f x=0) := by
  let g : V →ₗ[F] W := {
    toFun := f
    map_add' := ad
    map_smul' := by
      intro c x
      have z : f 0=0 := by have a := ad 0 0;rw [zero_add,dbl] at a;exact a
      rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [z]}
  let K := LinearMap.ker g
  have k0 (x : K) : f x.val=0 := x.property
  have dim : Fintype.card I ≤ Module.finrank F K+S.card := by
    have a := LinearMap.finrank_range_add_finrank_ker g
    have b := Submodule.finrank_le (LinearMap.range g)
    have t := C.size
    rw [Q3798Fourier.count V] at t
    have e := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) t
    unfold K;omega
  obtain ⟨j,hj⟩ := card_pos.mp (by rw [card_compl];omega : 0 < (Sᶜ).card)
  let T := (Sᶜ).erase j
  let L := ↥T → F
  let h (l : L) (x y : K) :=
    ∑ i : T, l i * det (C.X x.val i.val) (C.X y.val i.val)
  let H (l : L) : LinearMap.BilinForm F K :=
    LinearMap.mk₂ F (h l)
      (by intro x y z; simp [h,C.ad,add_det,mul_add,sum_add_distrib])
      (by intro c x y; rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [h,c0,det])
      (by intro x y z; simp [h,C.ad,det_add,mul_add,sum_add_distrib])
      (by intro c x y; rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [h,c0,det])
  have eq (l : L) (x y : K) : H l x y=h l x y := rfl
  have t : Module.finrank F L<Module.finrank F K := by
    unfold L T
    rw [Module.finrank_pi,Fintype.card_coe,card_erase_of_mem hj,card_compl]
    omega
  have e := quartic_alternating_zero_count H
    (by
      intro l k x y
      rw [eq,eq,eq]
      unfold h
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i _ => add_mul (l i) (k i) _)
    (by intro l x y; rw [eq,eq];unfold h;exact sum_congr rfl fun i _ => by rw [det_symm])
    (by intro l x; simp [eq,h,det_self]) (by change 3≤Module.finrank F K;omega) t
  have test (x y : K) : (∀ l : L, H l x y=0) ↔ compat (C.X x.val) (C.X y.val) := by
    constructor
    · intro a
      have z (i) (hi : i≠j) : det (C.X x.val i) (C.X y.val i)=0 := by
        by_cases p : i∈S
        · exact localZero i p _ _ (k0 x) (k0 y)
        let u : T := ⟨i,mem_erase.mpr ⟨hi,mem_compl.mpr p⟩⟩
        have w := a (fun k => if k=u then 1 else 0)
        simpa [eq,h,u] using w
      intro i
      by_cases p : i=j
      · subst i
        have iso := C.iso x.val y.val
        unfold form at iso
        rw [sum_eq_single j (fun i _ hi => z i hi) (by simp)] at iso
        exact iso
      exact z i p
    intro b l
    rw [eq]
    exact sum_eq_zero fun i _ => by rw [b i.val,mul_zero]
  simp_rw [test] at e
  have convK (r : V → ℕ) : ∑ x : K, r x.val=∑ x : V, if f x=0 then r x else 0 := by
    rw [←sum_filter]
    apply sum_bij (fun x _ => x.val)
    · exact fun x _ => mem_filter.mpr ⟨mem_univ _,k0 x⟩
    · exact fun _ _ _ _ u => Subtype.ext u
    · intro x hx
      exact ⟨⟨x,(mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
    · intros;rfl
  have inner (x : V) := convK (fun y => if compat (C.X x) (C.X y) then 1 else 0)
  simp_rw [inner] at e
  rw [convK (fun x => ∑ y, if f y=0 then (if compat (C.X x) (C.X y) then 1 else 0) else 0)] at e
  have r : (∑ x, if f x=0 then ∑ y, if f y=0 then (if compat (C.X x) (C.X y) then 1 else 0) else 0 else 0)=
      edges C (fun x => f x=0) := by
    unfold edges
    refine sum_congr rfl fun x _ => ?_
    by_cases k : f x=0 <;> simp [k,ite_and]
  rwa [r] at e

end
end Q3798Pins


open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
namespace Q3798Pins
open Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  (C : Code I V)

def lineZero (a : V → F) (i : I) :=
  ∀ x y, a x=0 → a y=0 → det (C.X x i) (C.X y i)=0

lemma two (v w : I) (ne : w≠v) (a p : V → F)
    (ha : ∀ x y, a (x+y)=a x+a y) (hp : ∀ x y, p (x+y)=p x+p y)
    (za : lineZero C a v) (zp : lineZero C p w)
    (n : 5 ≤ Fintype.card I) :
    4 ∣ edges C (fun x => a x=0 ∧ p x=0) := by
  let f (x) : F × F := (a x,p x)
  have eq : (fun x => a x=0 ∧ p x=0) = (fun x => f x=0) := by
    funext x;exact propext ⟨fun h => Prod.ext h.1 h.2,fun h =>
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  rw [eq]
  apply div_edges C f (fun x y => Prod.ext (ha x y) (hp x y)) {w,v}
  · rw [card_pair ne,Module.finrank_prod,Module.finrank_self]
  · rw [card_pair ne];exact n
  intro i hi x y hx hy
  rw [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact zp x y (congrArg Prod.snd hx) (congrArg Prod.snd hy)
  exact za x y (congrArg Prod.fst hx) (congrArg Prod.fst hy)

lemma pick (v w u : I) (nw : w≠v) (nu : u≠v) (a p q : V → F)
    (ha : ∀ x y, a (x+y)=a x+a y) (hp : ∀ x y, p (x+y)=p x+p y)
    (hq : ∀ x y, q (x+y)=q x+q y)
    (za : lineZero C a v) (zp : lineZero C p w) (zq : lineZero C q u)
    (root : ∀ x, C.X x v=0 ↔ a x=0 ∧ p x+q x=0)
    (n : 5 ≤ Fintype.card I) (mass : edges C (fun x => C.X x v=0)%4=2) :
    ∃ x, a x=0 ∧ p x≠0 ∧ q x=0 ∧ ¬4 ∣ row C a x := by
  refine three C a p q ha hp hq ?_ (two C v w nw a p ha hp za zp n)
    (two C v u nu a q ha hq za zq n) ?_
  · apply div_edges C a ha {v}
    · rw [Module.finrank_self,card_singleton]
    · rw [card_singleton];omega
    intro i h
    rw [mem_singleton] at h;subst i;exact za
  rwa [←show (fun x => C.X x v=0)=(fun x => a x=0 ∧ p x+q x=0) from funext (fun x => propext (root x))]

lemma row_two (a : V → F) (x : V) (nx : x≠0) (h : ¬4 ∣ row C a x)
    (whole : ∀ y, compat (C.X x) (C.X y) → a y=0) :
    (∑ y, if compat (C.X x) (C.X y) then 1 else (0:ℕ))=2 := by
  let f (y : V) (i : I) := det (C.X x i) (C.X y i)
  have ad (y z) : f (y+z)=f y+f z := by funext i;simp [f,C.ad,det_add]
  have t (y) : f y=0 ↔ compat (C.X x) (C.X y) := by
    simp only [compat,funext_iff,f,Pi.zero_apply]
  obtain ⟨d,e,_⟩ := kernel_size f ad
  simp_rw [t] at e
  have z : row C a x=2^d := by
    rw [row,←e]
    exact sum_congr rfl fun y _ => if_congr ⟨fun p => p.2,fun p => ⟨whole _ p,p⟩⟩ rfl rfl
  rw [e]
  rw [z] at h
  have up : d<2 := by
    by_contra! k
    exact h (show 2^2 ∣ (2:ℕ)^d from pow_dvd_pow 2 k)
  interval_cases d
  · rw [sum_boole,Nat.cast_id,pow_zero] at e
    obtain ⟨y,ky⟩ := card_eq_one.mp e
    have m (z : V) (hz : compat (C.X x) (C.X z)) : z=y := by
      rw [←mem_singleton,←ky]
      exact mem_filter.mpr ⟨mem_univ _,hz⟩
    exact absurd ((m x (by intro i;rw [det_self])).trans
      (m 0 (by intro i;rw [c0];simp [det])).symm) nx
  rfl
end
end Q3798Pins

namespace Q3798Graph
open SimpleGraph Q3798Fourier Q3798Pins
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

lemma four_edges (v : I) (r s : G.edgeSet) (hr : r∈star G v) (hs : s∈star G v) (ne : r≠s)
    (q : (star G v).card=4) :
    ∃ t u : G.edgeSet, t≠r ∧ t≠s ∧ u≠r ∧ u≠s ∧ t≠u ∧
      ∀ x, bd G x v=x r+x s+x t+x u := by
  have h : s∈(star G v).erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have c : (((star G v).erase r).erase s).card=2 := by
    rw [card_erase_of_mem h,card_erase_of_mem hr,q]
  obtain ⟨t,u,tu,d⟩ := card_eq_two.mp c
  have m (e) (b : e∈({t,u} : Finset G.edgeSet)) : e≠r ∧ e≠s := by
    rw [←d] at b
    exact ⟨(mem_erase.mp (mem_erase.mp b).2).1,(mem_erase.mp b).1⟩
  obtain ⟨tr,ts⟩ := m t (by simp)
  obtain ⟨ur,us⟩ := m u (by simp)
  refine ⟨t,u,tr,ts,ur,us,tu,fun x => ?_⟩
  rw [bd,←add_sum_erase _ _ hr,←add_sum_erase _ _ h,d,sum_pair tu,add_assoc,add_assoc]

lemma pin_line (v : I) (r s : G.edgeSet) (hr : r∈star G v) (hs : s∈star G v) (ne : r≠s)
    (a : pinned G p → F) (test : ∀ x, a x=0 → x.val r=x.val s) :
    lineZero (coding G reg p hc) a v := by
  intro x y hx hy
  obtain ⟨t,u,_,_,_,_,_,q⟩ := four_edges G v r s hr hs ne ((card_star G v).trans (reg.degree_eq v))
  have e (x : pinned G p) (h : a x=0) : x.val t=x.val u := by
    have b := q x.val
    rw [pin_bd G p x,Pi.zero_apply,test x h,dbl,zero_add] at b
    exact add_right_cancel (b.symm.trans (dbl _).symm)
  change Q3798Plane.det (proj G reg x.val v) (proj G reg y.val v)=0
  rw [local_det G reg _ _ (pin_bd G p x) (pin_bd G p y),q]
  simp only [Pi.mul_apply,test x hx,test y hy,e x hx,e y hy,dbl,zero_add]

lemma pin_local (v : I) (s t : G.edgeSet) (hp : p∈star G v) (hs : s∈star G v) (ht : t∈star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t) :
    (∀ x : pinned G p, (coding G reg p hc).X x v=0 ↔ x.val s=0 ∧ x.val t=0) ∧
    (∀ x y : pinned G p, x.val s=0 → x.val t≠0 →
      Q3798Plane.compat ((coding G reg p hc).X x) ((coding G reg p hc).X y) → y.val s=0) := by
  have hm : t∈((star G v).erase p).erase s :=
    mem_erase.mpr ⟨st.symm,mem_erase.mpr ⟨pt.symm,ht⟩⟩
  have hr : s∈(star G v).erase p := mem_erase.mpr ⟨ps.symm,hs⟩
  have card : ((((star G v).erase p).erase s).erase t).card=1 := by
    rw [card_erase_of_mem hm,card_erase_of_mem hr,card_erase_of_mem hp,card_star,reg.degree_eq]
  obtain ⟨u,h⟩ := card_eq_one.mp card
  have m (e) (he : e∈star G v) : e=p ∨ e=s ∨ e=t ∨ e=u := by
    by_cases a : e=p
    · exact .inl a
    by_cases b : e=s
    · exact .inr (.inl b)
    by_cases c : e=t
    · exact .inr (.inr (.inl c))
    exact .inr (.inr (.inr (mem_singleton.mp (h ▸ mem_erase.mpr
      ⟨c,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,he⟩⟩⟩))))
  have q (x) : bd G x v=x p+(x s+(x t+x u)) := by
    rw [bd,←add_sum_erase _ _ hp,←add_sum_erase _ _ hr,←add_sum_erase _ _ hm,h,sum_singleton]
  have b (x : pinned G p) : x.val s+(x.val t+x.val u)=0 := by
    have r := q x.val
    rw [pin_bd G p x,Pi.zero_apply,pin_bit G p x,zero_add] at r;exact r.symm
  constructor
  · intro x
    rw [pin_flat G reg p hc v hp]
    simp only [←enc_zero,enc_dec]
    refine ⟨fun k => ⟨k _ hs,k _ ht⟩,?_⟩
    rintro ⟨r,d⟩ e he
    rcases m e he with rfl|rfl|rfl|rfl
    · exact pin_bit _ _ _
    · exact r
    · exact d
    · simpa only [r,d,zero_add] using b x
  intro x y e nz hy
  have z := hy v
  change Q3798Plane.det (proj G reg x.val v) (proj G reg y.val v)=0 at z
  rw [local_det G reg _ _ (pin_bd G p x) (pin_bd G p y),q] at z
  simp only [Pi.mul_apply,pin_bit G p x,e,zero_mul,zero_add] at z
  have l := b x
  rw [e,zero_add] at l
  exact (by decide : ∀ a b c d f : F, a≠0 → a+b=0 → a*c+b*d=0 → f+(c+d)=0 → f=0)
    _ _ _ _ _ nz l z (b y)


lemma lower (X : Finset G.edgeSet) (a : X∈family G) (ne : X≠∅) : 2 ≤ Q3798.cnt (family G) X := by
  have e : (∅ : Finset G.edgeSet)∈family G := by simp [even_mem,bd,enc,funext_iff]
  have s : {X,∅} ⊆ ((family G).filter fun Y => Y ⊆ X) := by
    intro Y h
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_filter.mpr ⟨a,Subset.rfl⟩
    exact mem_filter.mpr ⟨e,empty_subset X⟩
  have t := card_le_card s
  rwa [card_pair ne] at t

lemma parts_of_two (n : 5 ≤ Fintype.card I) (x : pinned G p) (ne : x≠0)
    (h : (∑ y, if Q3798Plane.compat ((coding G reg p hc).X x) ((coding G reg p hc).X y)
      then 1 else (0:ℕ))=2) :
    dec x.val ∈ parts G tour := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let X := dec x.val
  have a : X∈family G := (pin_mem G p x).1
  have b : Xᶜ∈family G := (complement_even G reg _).mpr a
  have ax : X≠∅ := by
    intro e
    apply ne
    apply Subtype.ext
    change x.val=0
    rw [←enc_dec x.val,show dec x.val=∅ from e]
    ext;simp [enc]
  have bx : Xᶜ≠∅ := nonempty_iff_ne_empty.mp ⟨p,mem_compl.mpr (pin_mem G p x).2⟩
  have d := comp_number G reg p hc x
  rw [h] at d
  change Q3798.cnt (family G) X*Q3798.cnt (family G) Xᶜ=2*2 at d
  have l := lower G X a ax
  have r := lower G Xᶜ b bx
  have c : Q3798.cnt (family G) X=2 := by nlinarith
  have f : Q3798.cnt (family G) Xᶜ=2 := by nlinarith
  have m := cnt_two G X c
  have s := cnt_two G Xᶜ f
  have q := card_add_card_compl X
  have t := regular_count G reg
  exact (parts_mem G tour X).mpr ⟨(tour_iff G X).mpr ⟨a,c,by omega⟩,
    (tour_iff G Xᶜ).mpr ⟨b,f,by omega⟩⟩

include reg hc in
lemma triangle_word (v w u : I) (nw : w≠v) (nu : u≠v) (s t r : G.edgeSet)
    (hp : p∈star G v) (hs : s∈star G v) (ht : t∈star G v)
    (hw : p∈star G w) (hr : r∈star G w)
    (hu : t∈star G u) (hy : r∈star G u)
    (ps : p≠s) (pt : p≠t) (st : s≠t) (pr : p≠r) (tr : t≠r)
    (n : 5≤Fintype.card I) (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) :
    ∃ X ∈ parts G tour, p∉X ∧ s∉X ∧ t∈X ∧ r∈X := by
  let C := coding G reg p hc
  let a := fun x : pinned G p => x.val s
  let d := fun x : pinned G p => x.val r
  let b := fun x : pinned G p => x.val t+x.val r
  have za : lineZero C a v := pin_line G reg p hc v p s hp hs ps a (fun x e => (pin_bit G p x).trans e.symm)
  have zd : lineZero C d w := pin_line G reg p hc w p r hw hr pr d (fun x e => (pin_bit G p x).trans e.symm)
  have zb : lineZero C b u := pin_line G reg p hc u t r hu hy tr b
    (fun x e => add_right_cancel (e.trans (dbl _).symm))
  have k := pin_local G reg p hc v s t hp hs ht ps pt st
  have l (x) : d x+b x=x.val t := by
    unfold d b
    rw [add_comm,add_assoc,dbl,add_zero]
  have root (x) : C.X x v=0 ↔ a x=0 ∧ d x+b x=0 := by rw [l];exact k.1 x
  have mass : edges C (fun x => C.X x v=0)%4=2 := by
    have h : (edges C (fun x => C.X x v=0):ZMod 4) =
        (Nat.card (unord (drop G v) SimpleGraph.IsTree):ZMod 4) := by
      simp only [edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      exact quartic_deleted_root_mass G reg p hc v hp n
    exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp h) m
  have ad (x y) : b (x+y)=b x+b y := add_add_add_comm _ _ _ _
  obtain ⟨x,sa,dx,bx,hx⟩ := pick C v w u nw nu a d b
    (fun _ _ => rfl) (fun _ _ => rfl) ad za zd zb root n mass
  have t0 : x.val t≠0 := by rw [←l,bx,add_zero];exact dx
  have nx : x≠0 := by intro e;subst x;exact t0 rfl
  have two := row_two C a x nx hx (fun y => k.2 x y sa t0)
  refine ⟨dec x.val,parts_of_two G reg p hc n x nx two,(pin_mem G p x).2,?_,?_,?_⟩
  · rw [←enc_zero,enc_dec];exact sa
  · exact not_not.mp (fun z => t0 (by rw [←enc_zero,enc_dec] at z;exact z))
  exact not_not.mp (fun z => dx (by rw [←enc_zero,enc_dec] at z;exact z))

end
end Q3798Graph

open scoped Classical in
theorem quartic_triangle_edge_pins {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5≤Fintype.card I)
    (v w u z : I) (vw : G.Adj v w) (vu : G.Adj v u) (wu : G.Adj w u)
    (vz : G.Adj v z) (wz : w≠z) (uz : u≠z)
    (m : Nat.card (Q3798Graph.unord (Q3798Graph.drop G v) SimpleGraph.IsTree)%4=2) :
    ∃ A B : SimpleGraph I, Disjoint A B ∧ A ⊔ B=G ∧ A.Connected ∧ A.IsRegularOfDegree 2 ∧
      B.Connected ∧ B.IsRegularOfDegree 2 ∧ A.Adj v w ∧ A.Adj v z ∧ B.Adj v u ∧ B.Adj w u := by
  classical
  let p : G.edgeSet := ⟨s(v,w),vw⟩
  let t : G.edgeSet := ⟨s(v,u),vu⟩
  let s' : G.edgeSet := ⟨s(v,z),vz⟩
  let r : G.edgeSet := ⟨s(w,u),wu⟩
  have ps : p≠s' := by simp [p,s',Subtype.ext_iff,Sym2.eq_iff,wz,vw.ne,vz.ne]
  have pt : p≠t := by simp [p,t,Subtype.ext_iff,Sym2.eq_iff,wu.ne,vw.ne,vu.ne]
  have st : s'≠t := by simp [s',t,Subtype.ext_iff,Sym2.eq_iff,uz.symm,vz.ne,vu.ne]
  have pr : p≠r := by simp [p,r,Subtype.ext_iff,Sym2.eq_iff,vw.ne,vu.ne]
  have tr : t≠r := by simp [t,r,Subtype.ext_iff,Sym2.eq_iff,vw.ne,vu.ne]
  obtain ⟨X,a,b,c,d,e⟩ := Q3798Graph.triangle_word G reg p hc v w u vw.ne.symm vu.ne.symm s' t r
    (by simp [Q3798Graph.mem_star,p]) (by simp [Q3798Graph.mem_star,s']) (by simp [Q3798Graph.mem_star,t])
    (by simp [Q3798Graph.mem_star,p]) (by simp [Q3798Graph.mem_star,r])
    (by simp [Q3798Graph.mem_star,t]) (by simp [Q3798Graph.mem_star,r]) ps pt st pr tr n m
  have k := (Q3798Graph.parts_mem G _ _).mp a
  have q := Q3798Graph.graph_pair G X
  exact ⟨Q3798Graph.graph G Xᶜ,Q3798Graph.graph G X,q.1.symm,(sup_comm _ _).trans q.2,
    k.2.1,k.2.2,k.1.1,k.1.2,(Q3798Graph.graph_mem G Xᶜ p).mpr (mem_compl.mpr b),
    (Q3798Graph.graph_mem G Xᶜ s').mpr (mem_compl.mpr c),
    (Q3798Graph.graph_mem G X t).mpr d,(Q3798Graph.graph_mem G X r).mpr e⟩
