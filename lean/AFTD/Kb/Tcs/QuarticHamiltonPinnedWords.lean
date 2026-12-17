import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Code

/-!
# quartic_hamilton_pinned_words

Topic: graphs   Node: 12fd8b330106

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Represent a pinned even edge coloring by the two differences of the first incident bit with the second and third. Connectivity gives injectivity. The incidence sum of coordinatewise products gives the local determinant. The compatible colorings before pinning are pairs of even masks on the two color classes, so for two regular color classes the pinned count is two exactly when both are connected.

On a finite connected simple quartic graph with a chosen edge, embed the binary even edge colorings zero there into one binary plane per vertex using bit differences at each star. Modulo four, unordered decompositions into two Hamilton cycles count the words nonzero everywhere with exactly two compatible words.
-/

open Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 4000
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)

def space : Submodule F (G.edgeSet → F) where
  carrier := {x | bd G x=0}
  add_mem' := by intro x y hx hy;exact (bd_add G x y).trans (by rw [show bd G x=0 from hx,show bd G y=0 from hy,zero_add])
  smul_mem' := by intro a x hx;exact (bd_smul G a x).trans (by rw [show bd G x=0 from hx,smul_zero])
  zero_mem' := by show bd G 0=0;ext;simp [bd]

def pinned (p : G.edgeSet) : Submodule F (G.edgeSet → F) where
  carrier := {x | bd G x=0 ∧ x p=0}
  add_mem' := by
    rintro x y ⟨hx,hp⟩ ⟨hy,hq⟩
    exact ⟨by rw [bd_add,hx,hy,zero_add],by rw [Pi.add_apply,hp,hq,zero_add]⟩
  smul_mem' := by
    rintro a x ⟨hx,hp⟩
    exact ⟨by rw [bd_smul,hx,smul_zero],by rw [Pi.smul_apply,hp,smul_zero]⟩
  zero_mem' := by exact ⟨by ext;simp [bd],rfl⟩

lemma pin_bd (x : pinned G p) : bd G x.val=0 := x.property.1
lemma pin_bit (x : pinned G p) : x.val p=0 := x.property.2
lemma pin_mem (x : pinned G p) : dec x.val∈family G ∧ p∉dec x.val := by
  rw [even_mem,←enc_zero,enc_dec]
  exact x.property

lemma pin_sum {A : Type*} [AddCommMonoid A] (f : Finset G.edgeSet → A) :
    ∑ x : pinned G p, f (dec x.val) = ∑ X ∈ (family G).filter (fun X => p∉X), f X := by
  apply sum_bij (fun x _ => dec x.val)
  · exact fun x _ => mem_filter.mpr (pin_mem G p x)
  · intro x _ y _ eq
    exact Subtype.ext (by simpa only [enc_dec] using congrArg enc eq)
  · intro X h
    rw [mem_filter,even_mem,←enc_zero] at h
    exact ⟨⟨enc X,h⟩,mem_univ _,dec_enc X⟩
  · intros;rfl

include reg in
lemma complement_even (X : Finset G.edgeSet) : Xᶜ∈family G ↔ X∈family G := by
  have z : bd G (fun _ => (1:F))=0 := by
    funext i
    simp only [bd,sum_const,card_star,reg.degree_eq,nsmul_eq_mul,Pi.zero_apply]
    decide
  rw [even_mem,even_mem,enc_compl]
  change bd G ((fun _ => (1:F))+enc X)=0 ↔ _
  rw [bd_add,z,zero_add]

include reg in
lemma order (hc : G.Connected) : Fintype.card (pinned G p)=2^Fintype.card I := by
  haveI : Nonempty I := hc.nonempty
  have eq := quartic_incidence_connectivity_count G univ
  have two := (labels_size G univ).2.mpr (by rwa [graph_all])
  rw [two,card_univ,show Fintype.card G.edgeSet=Fintype.card I+Fintype.card I by
      have r := regular_count G reg;omega,pow_add,←mul_assoc,Q3798.cnt,
      filter_true_of_mem (fun x _ => subset_univ x)] at eq
  have l := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^Fintype.card I) eq
  rw [halving p _ (complement_even G reg)] at l
  have e := pin_sum G p (fun _ => (1:ℕ))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at e
  omega

def stars (reg : G.IsRegularOfDegree 4) (i : I) : Fin 4 ≃ ↥(star G i) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,card_star,reg.degree_eq])

def bit4 (reg : G.IsRegularOfDegree 4) (x : G.edgeSet → F) (i : I) (k : Fin 4) :=
  x (stars G reg i k).val

def localPair (x : Fin 4 → F) : Q3798Plane.P := (x 0+x 1,x 0+x 2)

def proj (reg : G.IsRegularOfDegree 4) (x : G.edgeSet → F) (i : I) :=
  localPair (bit4 G reg x i)

include reg in
lemma star_sum {A : Type} [AddCommMonoid A] (f : G.edgeSet → A) (i : I) :
    ∑ e ∈ star G i, f e = ∑ k, f (stars G reg i k).val := by
  rw [←sum_coe_sort]
  exact (Equiv.sum_comp (stars G reg i) (fun e => f e.val)).symm

lemma parity4 (x : G.edgeSet → F) (h : bd G x=0) (i : I) :
    bit4 G reg x i 0+bit4 G reg x i 1+bit4 G reg x i 2+bit4 G reg x i 3=0 := by
  have e := congrFun h i
  rw [bd,star_sum G reg,Fin.sum_univ_four] at e
  exact e

lemma flat (x : G.edgeSet → F) (h : bd G x=0) (i : I) :
    proj G reg x i=0 ↔ ∀ e ∈ star G i, x e=bit4 G reg x i 0 := by
  have q (a b c d : F) : a+b+c+d=0 → ((a+b,a+c)=(0:Q3798Plane.P) ↔ a=b ∧ a=c ∧ a=d) :=
    by decide +revert
  unfold proj localPair
  rw [q _ _ _ _ (parity4 G reg x h i)]
  constructor
  · rintro ⟨a,b,c⟩ e he
    obtain ⟨k,hk⟩ := (stars G reg i).surjective ⟨e,he⟩
    rw [←show (stars G reg i k).val=e from congrArg Subtype.val hk]
    change bit4 G reg x i k=_
    fin_cases k
    · rfl
    · exact a.symm
    · exact b.symm
    · exact c.symm
  intro k
  exact ⟨(k _ (stars G reg i 1).property).symm,(k _ (stars G reg i 2).property).symm,
    (k _ (stars G reg i 3).property).symm⟩

lemma full_degree (x : G.edgeSet → F) (h : bd G x=0) (i : I) :
    proj G reg x i≠0 ↔ (graph G (dec x)).degree i=2 := by
  have e : (graph G (dec x)).degree i=∑ p ∈ star G i, (x p).val := by
    rw [graph_degree]
    have a (p : G.edgeSet) : (x p).val = if x p=1 then 1 else 0 :=
      (by decide : ∀ z : F, z.val = if z=1 then 1 else 0) _
    simp_rw [a]
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext;simp [dec,mem_star,and_comm]
  rw [e,star_sum G reg,Fin.sum_univ_four]
  exact (by decide : ∀ a b c d : F, a+b+c+d=0 →
    ((a+b,a+c)≠(0:Q3798Plane.P) ↔ a.val+b.val+c.val+d.val=2)) _ _ _ _ (parity4 G reg x h i)

lemma local_det (x y : G.edgeSet → F) (hx : bd G x=0) (hy : bd G y=0) (i : I) :
    Q3798Plane.det (proj G reg x i) (proj G reg y i) = bd G (x*y) i := by
  rw [bd,star_sum G reg,Fin.sum_univ_four]
  exact (by decide : ∀ a b c d e f g h : F, a+b+c+d=0 → e+f+g+h=0 →
    Q3798Plane.det (a+b,a+c) (e+f,e+g)=a*e+b*f+c*g+d*h)
    _ _ _ _ _ _ _ _ (parity4 G reg x hx i) (parity4 G reg y hy i)

lemma proj_add (x y : G.edgeSet → F) : proj G reg (x+y)=proj G reg x+proj G reg y := by
  funext i
  exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

lemma proj_inj (hc : G.Connected) : Function.Injective (fun x : pinned G p => proj G reg x.val) := by
  intro x y eq
  let z := x+y
  have hz : proj G reg z.val=0 := by
    change proj G reg (x.val+y.val)=0
    rw [proj_add,show proj G reg x.val=proj G reg y.val from eq,dbl]
  let b := fun i => bit4 G reg z.val i 0
  have k (i) (e : G.edgeSet) (h : i∈e.val) : z.val e=b i :=
    (flat G reg _ (pin_bd G p z) i).mp (congrFun hz i) e ((mem_star G _ _).mpr h)
  have con (i j) : b i=b j := by
    obtain ⟨w⟩ := hc i j
    induction w with
    | nil => rfl
    | @cons i j l h w ih =>
      let e : G.edgeSet := ⟨s(i,j),h⟩
      exact (k i e (by simp [e])).symm.trans ((k j e (by simp [e])).trans ih)
  obtain ⟨a,_,ha,_,_⟩ := ends G p
  have e : z=0 := by
    apply Subtype.ext
    funext r
    obtain ⟨i,j,he,_,_⟩ := ends G r
    exact (k i r (by simp [he])).trans ((con i a).trans
      ((k a p (by simp [ha])).symm.trans (pin_bit G p z)))
  exact add_right_cancel (show x+y=y+y from e.trans (dbl y).symm)

def coding (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected) :
    Q3798Plane.Code I (pinned G p) where
  X x := proj G reg x.val
  ad x y := proj_add G reg _ _
  inj := proj_inj G reg p hc
  size := order G reg p hc
  iso x y := by
    unfold Q3798Plane.form
    simp_rw [local_det G reg _ _ (pin_bd G p x) (pin_bd G p y)]
    exact bd_sum _ _

end
end Q3798Graph

open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def both (X : Finset G.edgeSet) := (family G).filter fun Y => X∩Y∈family G

lemma split_even (X Y : Finset G.edgeSet) : Y∈both G X ↔ X∩Y∈family G ∧ Xᶜ∩Y∈family G := by
  have h : enc (Xᶜ∩Y)=enc Y + enc (X∩Y) := by
    funext i
    by_cases a : i∈X <;> by_cases b : i∈Y <;> simp [enc,a,b] <;> decide
  simp only [both,mem_filter,even_mem,h,bd_add]
  exact ⟨fun ⟨a,b⟩ => ⟨b,by rw [a,b,zero_add]⟩,fun ⟨a,b⟩ => ⟨by rwa [a,add_zero] at b,a⟩⟩

lemma both_count (X : Finset G.edgeSet) :
    (both G X).card=Q3798.cnt (family G) X*Q3798.cnt (family G) Xᶜ := by
  unfold Q3798.cnt
  rw [←card_product]
  have q (Y : Finset G.edgeSet) : (X∩Y)∪(Xᶜ∩Y)=Y := by ext;simp;tauto
  apply card_bij (fun Y _ => (X∩Y,Xᶜ∩Y))
  · intro Y h
    obtain ⟨a,b⟩ := (split_even G X Y).mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨a,inter_subset_left⟩,mem_filter.mpr ⟨b,inter_subset_left⟩⟩
  · intro y _ z _ h
    rw [←q y,←q z,Prod.mk.inj h |>.1,Prod.mk.inj h |>.2]
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ca,sa⟩ := mem_filter.mp ha
  obtain ⟨cb,sb⟩ := mem_filter.mp hb
  have e : X∩(a∪b)=a := by
    ext i
    have r : i∈a → i∈X := fun hi => sa hi
    have t : i∈b → i∉X := fun hi => mem_compl.mp (sb hi)
    simp;tauto
  have f : Xᶜ∩(a∪b)=b := by
    ext i
    have r : i∈a → i∈X := fun hi => sa hi
    have t : i∈b → i∉X := fun hi => mem_compl.mp (sb hi)
    simp;tauto
  exact ⟨a∪b,(split_even G _ _).mpr (by rw [e,f];exact ⟨ca,cb⟩),Prod.ext e f⟩

include reg in
lemma both_compl (X : Finset G.edgeSet) (a : X∈family G) (Y : Finset G.edgeSet) :
    Yᶜ∈both G X ↔ Y∈both G X := by
  have h : enc (X∩Yᶜ)=enc X+enc (X∩Y) := by
    funext i
    by_cases iX : i∈X <;> by_cases iY : i∈Y <;> simp [enc,iX,iY] <;> decide
  rw [both,mem_filter,mem_filter,complement_even G reg Y,even_mem G (X∩Yᶜ),
    even_mem G (X∩Y),h,bd_add,(even_mem G _).mp a,zero_add]

lemma compat_dec (x y : pinned G p) :
    Q3798Plane.compat ((coding G reg p hc).X x) ((coding G reg p hc).X y) ↔
      dec x.val ∩ dec y.val∈family G := by
  rw [even_mem,enc_inter,enc_dec,enc_dec]
  change (∀ i, Q3798Plane.det (proj G reg x.val i) (proj G reg y.val i)=0) ↔
    bd G (x.val*y.val)=0
  simp only [local_det G reg _ _ (pin_bd G p x) (pin_bd G p y),funext_iff,Pi.zero_apply]

lemma comp_number (x : pinned G p) :
    Q3798.cnt (family G) (dec x.val)*Q3798.cnt (family G) (dec x.val)ᶜ =
    2*(∑ y : pinned G p, if Q3798Plane.compat ((coding G reg p hc).X x) ((coding G reg p hc).X y)
      then (1:ℕ) else 0) := by
  simp_rw [compat_dec G reg p hc]
  rw [pin_sum G p (fun Y => if dec x.val ∩ Y∈family G then (1:ℕ) else 0),sum_boole,Nat.cast_id,
    ←both_count,halving p _ (both_compl G reg _ (pin_mem G p x).1)]
  congr 2
  ext
  simp [both,and_assoc,and_comm,and_left_comm]

lemma regular_pair (x : pinned G p) :
    (∀ i, (coding G reg p hc).X x i≠0) ↔
    (graph G (dec x.val)).IsRegularOfDegree 2 ∧ (graph G (dec x.val)ᶜ).IsRegularOfDegree 2 := by
  have d (i) : (graph G (dec x.val)).degree i + (graph G (dec x.val)ᶜ).degree i=4 := by
    have e (Y : Finset G.edgeSet) : (graph G Y).degree i=((star G i).filter fun p => p∈Y).card := by
      rw [graph_degree]
      congr 1
      ext;simp [mem_star,and_comm]
    rw [e,e]
    simp only [mem_compl,card_filter_add_card_filter_not,card_star,reg.degree_eq]
  change (∀ i, proj G reg x.val i≠0) ↔ _
  simp_rw [full_degree G reg _ (pin_bd G p x)]
  exact ⟨fun h => ⟨h,fun i => by have t := d i;rw [h i] at t;omega⟩, fun h => h.1⟩

include hc in
lemma regular_conn (X : Finset G.edgeSet) (r : (graph G X).IsRegularOfDegree 2) :
    2 ≤ Q3798.cnt (family G) X ∧ (Q3798.cnt (family G) X=2 ↔ (graph G X).Connected) := by
  haveI : Nonempty I := hc.nonempty
  have k : X.card=Fintype.card I := by
    have e := zero_count G X
    simp_rw [←graph_degree G X,r.degree_eq] at e
    simp at e
    omega
  have e := quartic_incidence_connectivity_count G X
  rw [k] at e
  rw [Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^Fintype.card I) e]
  exact labels_size G X

def tour (A : SimpleGraph I) := A.Connected ∧ A.IsRegularOfDegree 2

lemma good_parts (x : pinned G p) :
    Q3798Plane.good (coding G reg p hc) x ↔ dec x.val ∈ parts G tour := by
  rw [Q3798Plane.good,regular_pair,parts_mem]
  unfold tour
  by_cases r : (graph G (dec x.val)).IsRegularOfDegree 2
  · by_cases s : (graph G (dec x.val)ᶜ).IsRegularOfDegree 2
    · obtain ⟨a,b⟩ := regular_conn G hc _ r
      obtain ⟨c,d⟩ := regular_conn G hc _ s
      rw [←b,←d]
      have z := comp_number G reg p hc x
      simp only [r,s,and_true,true_and]
      constructor
      · intro h
        rw [h] at z
        constructor <;> nlinarith
      rintro ⟨e,f⟩
      rw [e,f] at z
      omega
    simp [s]
  simp [r]

lemma tour_mem (X : Finset G.edgeSet) (h : X ∈ parts G tour) : X∈family G := by
  have q := ((parts_mem G tour _).mp h).1.2
  rw [family_spec]
  intro i
  rw [←graph_degree G,q.degree_eq]
  decide

end
end Q3798Graph

open scoped Classical in
theorem quartic_hamilton_pinned_words {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) :
    (∑ x, if Q3798Plane.good (Q3798Graph.coding G reg p hc) x then (1:ZMod 4) else 0) =
    (Nat.card (Q3798Graph.unord G Q3798Graph.tour) : ZMod 4) := by
  classical
  simp_rw [Q3798Graph.good_parts G reg p hc]
  rw [Q3798Graph.pin_sum G p (fun X => if X∈Q3798Graph.parts G Q3798Graph.tour then (1:ZMod 4) else 0),
    sum_boole,←Q3798Graph.pinned_parts G p]
  congr 2
  ext X
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Q3798Graph.tour_mem G _ h.1,h.2⟩,h.1⟩⟩
