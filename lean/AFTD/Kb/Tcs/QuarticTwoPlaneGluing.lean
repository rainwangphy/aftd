import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.TreePartitionBoundaryProjection
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticFourBitBoundaryTransfer
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Supp
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# quartic_two_plane_gluing

Topic: graphs   Node: 115c5aff107b

Provenance: helper lemma. OP-3798, derived here by splitting the six edges into two triples. Compare the edge-pair parity theorem https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 and the earlier three-deletion congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ .

Let C and R be self-dual additive binary codes on I plus two boundary sites and J plus two boundary sites, respectively, with at least three inner sites on each side. For boundary words s,t on the two sites, raw counts ordered pairs with these boundary words and zero determinant at every inner site. The table rooted at a given i in I also requires both words zero at i. Then modulo four the inner product of rooted C i with raw R equals the inner product of lineSum of raw C with raw R. The latter sums the restrictions requiring both words on the same specified line at the first boundary site, over all three lines.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4200
namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  (C : Code (I ⊕ Bool) V)

def bdry (x : V) : W := (C.X x (.inr false),C.X x (.inr true))
def inner (x : V) (i : I) := C.X x (.inl i)
def tab (f : V → P) (s t : W) : D :=
  ∑ x,∑ y,if bdry C x=s ∧ bdry C y=t ∧ compat (inner C x) (inner C y) ∧
    f x=0 ∧ f y=0 then 1 else 0
def raw := tab C (fun _ => 0)
def rooted (i : I) := tab C (fun x => inner C x i)

lemma addB (x y : V) : bdry C (x+y)=bdry C x+bdry C y := by simp [bdry,C.ad]
lemma zeroB : bdry C 0=0 := by simp [bdry,c0]
lemma addI (x y : V) : inner C (x+y)=inner C x+inner C y := by ext <;> simp [inner,C.ad]
lemma zeroI : inner C 0=0 := by ext <;> simp [inner,c0]
lemma addO (s t u : W) : om (s+t) u=om s u+om t u := by simp [om,add_det];ring
lemma osym (s t : W) : om s t=om t s := by simp only [om,det_symm s.1 t.1,det_symm s.2 t.2]
lemma iForm (x y : V) : form (inner C x) (inner C y)=om (bdry C x) (bdry C y) := by
  have h := C.iso x y
  rw [form,Fintype.sum_sum_type,Fintype.sum_bool,add_comm (det _ _ : F)] at h
  exact add_right_cancel (h.trans (dbl _).symm)
lemma iZero {x y : V} (h : compat (inner C x) (inner C y)) :
    om (bdry C x) (bdry C y)=0 := by rw [←iForm,form];exact sum_eq_zero fun i _ => h i

lemma pair_tab (f : V → P) (ad : ∀ x y,f (x+y)=f x+f y) : PairTable (tab C f) := by
  constructor
  · intro s t
    unfold tab
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [dual_compat (inner C y) (inner C x)]
    apply if_congr _ rfl rfl;tauto
  · intro s t
    unfold tab
    refine sum_congr rfl fun x _ => ?_
    rw [←Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : bdry C x=s
    · by_cases k : f x=0
      · have eq : compat (inner C x) (inner C (y+x)) ↔ compat (inner C x) (inner C y) :=
          by simp [compat,addI,det_add,det_self]
        simp only [Equiv.coe_addRight,addB,ad,eq,k,h,add_zero,add_left_inj]
      simp [k]
    simp [h]
  · intro s t ne
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg ?_
    rintro ⟨rfl,rfl,h,_⟩
    exact ne (iZero C h)

lemma pair_raw : PairTable (raw C) := pair_tab C _ (by simp)
lemma pair_rooted (i : I) : PairTable (rooted C i) :=
  pair_tab C _ (by simp [addI])

lemma swap4 {X Y : Type} [Fintype X] [Fintype Y] (f : X → X → Y → Y → D) :
    (∑ s,∑ t,∑ x,∑ y,f s t x y)=(∑ x,∑ y,∑ s,∑ t,f s t x y) := by
  rw [←Fintype.sum_prod_type',←Fintype.sum_prod_type' (fun x y => ∑ s,∑ t,f s t x y)]
  simp_rw [←Fintype.sum_prod_type' (f _ _),←Fintype.sum_prod_type' (fun s t => f s t _ _)]
  rw [sum_comm]

lemma tab_sum (f : V → P) (g : Table) : join (tab C f) g=
    ∑ x, ∑ y, if compat (inner C x) (inner C y) ∧ f x=0 ∧ f y=0
      then g (bdry C x) (bdry C y) else 0 := by
  simp only [join,tab,sum_mul]
  rw [swap4]
  simp [ite_and,ite_mul]

lemma sum0 {U Z : Type} [Fintype U] [Fintype Z] [DecidableEq Z] [AddCommGroup U] [AddCommGroup Z]
    [Module F U] [Module F Z] (g : U → Z) (h : ∀ x y,g (x+y)=g x+g y)
    (k : ℕ) (hk : Module.finrank F Z+k≤Module.finrank F U) :
    2^k ∣ (∑ x : U,if g x=0 then 1 else (0:ℕ)) := by
  have zero : g 0=0 := by have v := h 0 0;rw [zero_add,dbl] at v;exact v
  let L : U →ₗ[F] Z :=
    { toFun := g
      map_add' := h
      map_smul' := by intro c x;rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [zero] }
  have a := LinearMap.finrank_range_add_finrank_ker L
  have b := Submodule.finrank_le (LinearMap.range L)
  rw [show (∑ x : U,if g x=0 then 1 else (0:ℕ))=Fintype.card (LinearMap.ker L) by
    rw [Fintype.card_subtype];simp [L], Q3798Fourier.count]
  exact pow_dvd_pow _ (by omega)

include C in
lemma finV : Module.finrank F V=Fintype.card I+2 := by
  have p := C.size
  rw [Q3798Fourier.count,Fintype.card_sum,Fintype.card_bool] at p
  exact Nat.pow_right_injective (by decide : 2≤(2:ℕ)) p

lemma four_kernel {U : Type} [Fintype U] [AddCommGroup U] [Module F U]
    (g : U → W) (h : ∀ x y,g (x+y)=g x+g y)
    (dim : 3≤Module.finrank F U) (n : 3≤Fintype.card I) (y : V) (hy : bdry C y=0) :
    (∑ z : U,∑ x : V,if bdry C x=g z ∧ compat (inner C x) (inner C y) then (1:D) else 0)=0 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let j := Classical.arbitrary I
  let T := {i : I // i≠j}
  let L := fun w : U×V => (bdry C w.2 + g w.1,
    fun i : T => det (inner C w.2 i.val) (inner C y i.val))
  have al : ∀ x y,L (x+y)=L x+L y := by
    intro w z
    simp only [L,Prod.fst_add,Prod.snd_add,h,addB,addI,Pi.add_apply,add_det,
      add_add_add_comm (bdry C w.2) (bdry C z.2)]
    rfl
  have c : Fintype.card T+1=Fintype.card I := by
    rw [show Fintype.card T=Fintype.card I-1 from Q3798Graph.noVertex j]
    omega
  have d := sum0 L al 2 (by
    simp only [W,P,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,finV C]
    omega)
  have eq (w : U×V) : L w=0 ↔ bdry C w.2=g w.1 ∧ compat (inner C w.2) (inner C y) := by
    constructor
    · intro e
      have t : bdry C w.2+g w.1=0 := congrArg Prod.fst e
      have z (i : I) (ne : i≠j) : det (inner C w.2 i) (inner C y i)=0 :=
        congrFun (congrArg Prod.snd e) ⟨i,ne⟩
      refine ⟨add_right_cancel (t.trans (dbl _).symm),?_⟩
      intro i
      by_cases p : i=j
      · subst i
        have q := iForm C w.2 y
        rw [form,sum_eq_single j (fun i _ ne => z i ne) (by simp),hy] at q
        simpa [om,det] using q
      exact z i p
    rintro ⟨e,u⟩
    exact Prod.ext (by simp [L,e,dbl]) (funext fun i => u i.val)
  simp_rw [eq] at d
  rw [Fintype.sum_prod_type] at d
  rw [←ZMod.natCast_eq_zero_iff] at d
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using d

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  (C : Code (I ⊕ Bool) V)

def q0 (t : W) := raw C t 0
lemma pzero (n : 3≤Fintype.card I)
    {U : Type} [AddCommGroup U] [Module F U] [Fintype U]
    (g : U → W) (h : ∀ x y,g (x+y)=g x+g y)
    (dim : 3≤Module.finrank F U) : (∑ z, q0 C (g z))=0 := by
  unfold q0 raw tab
  conv => lhs;enter [2,z];rw [sum_comm]
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : bdry C y=0
  · simpa [hy] using four_kernel C g h dim n y hy
  simp [hy]

lemma pair_zero_tab (f : V → P) (h : ∀ x y,f (x+y)=f x+f y) (s : W) (d : D)
    (ev : 2*d=0) :
    tab C f s 0*d=(∑ x : V,if bdry C x=s ∧ f x=0 then d else 0) := by
  have f0 : f 0=0 := by have b := h 0 0;rw [zero_add,dbl] at b;exact b
  unfold tab
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm,sum_eq_single 0]
  · simp [zeroI,zeroB,f0,compat,det]
  · intro y _ ny
    by_cases hy : bdry C y=0 ∧ f y=0
    · apply sum_involution (fun x _ => x+y)
      · intro x _
        have k : compat (inner C (x+y)) (inner C y) ↔ compat (inner C x) (inner C y) := by
          simp [addI,compat,add_det,det_self]
        simp only [addB,hy.1,add_zero,k,h,hy.2,←two_mul]
        split <;> simp [ev]
      · intro x _ _ e
        exact ny (add_left_cancel (e.trans (add_zero x).symm))
      · intros;exact mem_univ _
      · intro x _;rw [add_assoc,dbl,add_zero]
    push Not at hy
    apply sum_eq_zero
    intro x _
    exact if_neg (fun a => hy a.2.1 a.2.2.2.2)
  simp

lemma q_even (n : 3≤Fintype.card I) (s : W) : 2*q0 C s=0 := by
  rw [mul_comm]
  unfold q0 raw
  rw [pair_zero_tab C _ (by simp) _ _ (by decide)]
  simp only [and_true]
  have k : 2 ∣ ∑ x : V,if bdry C x=s then 1 else (0:ℕ) := by
    by_cases e : ∃ x, bdry C x=s
    · obtain ⟨x,rfl⟩ := e
      rw [←Equiv.sum_comp (Equiv.addRight x)]
      have z (y : V) : bdry C (y+x)=bdry C x ↔ bdry C y=0 := by
        rw [addB];exact add_eq_right
      simp only [Equiv.coe_addRight,z]
      simpa using sum0 _ (addB C) 1 (by rw [finV C];simp [W,P,Module.finrank_prod];omega)
    push Not at e
    simp [e]
  obtain ⟨m,h⟩ := k
  have t := congrArg (fun r : ℕ => (r:D)*2) h
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    sum_mul,ite_mul,one_mul,zero_mul,mul_right_comm (2:D) (m:D),show (2:D)*2=0 by decide] using t

lemma q_lin (n : 3≤Fintype.card I) (s t u : W) :
    diff (q0 C) s (t+u)=diff (q0 C) s t + diff (q0 C) s u := by
  let g := fun b : F×P => b.1 • s + b.2.1 • t + b.2.2 • u
  have a (x y) : g (x+y)=g x+g y := by
    simp only [g,Prod.fst_add,Prod.snd_add,add_smul]
    abel
  have z := pzero C n g a (by simp [P,Module.finrank_prod])
  have h (f : F → D) : (∑ i,f i)=f 0+f 1 := by
    rw [show (univ:Finset F)={0,1} by decide]
    simp
  simp only [Fintype.sum_prod_type,h,g,zero_smul,one_smul,zero_add,add_zero,add_assoc] at z
  unfold diff
  linear_combination z - (q_even C n 0) - (q_even C n s) -
    (q_even C n t) - (q_even C n u) - (q_even C n (s+t)) - (q_even C n (s+u))

lemma q_low {J U : Type} [Fintype J] [DecidableEq J] [Fintype U] [AddCommGroup U]
    [Module F U] (R : Code (J ⊕ Bool) U) (n : 3≤Fintype.card I) (m : 3≤Fintype.card J)
    (i : I) : (∑ s, rooted C i s 0 * raw R s 0)=0 := by
  let L : V →ₗ[F] P := {
    toFun := fun x => inner C x i
    map_add' := by intro x y;simp [addI]
    map_smul' := by intro c x;rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [zeroI] }
  let K := LinearMap.ker L
  have dim : 3≤Module.finrank F K := by
    have a := LinearMap.finrank_range_add_finrank_ker L
    have b := Submodule.finrank_le (LinearMap.range L)
    rw [finV C] at a
    rw [show Module.finrank F P=2 by simp [P,Module.finrank_prod]] at b
    unfold K;omega
  have eq (s : W) : rooted C i s 0 * raw R s 0 =
      ∑ x : V, if bdry C x=s ∧ inner C x i=0 then q0 R s else 0 :=
    pair_zero_tab C _ (by simp [addI]) _ _ (q_even R m s)
  simp_rw [eq]
  rw [sum_comm]
  have t := pzero R m (fun x : K=>bdry C x.val) (fun x y=>addB C _ _) dim
  have f (x : V) : (∑ s, if bdry C x=s ∧ inner C x i=0 then q0 R s else 0)=
      if inner C x i=0 then q0 R (bdry C x) else 0 := by simp [ite_and]
  simp_rw [f]
  rw [←sum_filter,←t]
  symm
  apply sum_bij (fun x _ => x.val)
  · intro x _;exact mem_filter.mpr ⟨mem_univ _,x.property⟩
  · intro x _ y _ t;exact Subtype.ext t
  · intro x h;exact ⟨⟨x,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩
  · intros;rfl

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  (C : Code (I ⊕ Bool) V)

def sheet (a : Table) (s t : W) := ∑ p : P, ∑ q : P,
    a (p.1 • s+p.2 • t) (q.1 • s+q.2 • t)

lemma psum (f : P → D) :
    (∑ p,f p)=f 0+f (e false)+f (e true)+f (e false+e true) := by
  rw [show (univ:Finset P)={0,e false,e true,e false+e true} by decide]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  abel

lemma sheet_sum {a : Table} (A : PairTable a) (ea : ∀ s,2*a s 0=0) (s t : W) :
    sheet a s t=diff (fun z=>a z 0) s t + 2*a s t := by
  have h (u : W) : a 0 u=a u 0 := A.flip _ _
  have k : a t s=a s t := A.flip _ _
  have r : a s (s+t)=a s t := by rw [add_comm,A.shift]
  have l : a t (s+t)=a s t := by rw [A.shift,k]
  have r' : a (s+t) s=a s t := (A.flip _ _).trans r
  have l' : a (s+t) t=a s t := (A.flip _ _).trans l
  simp only [sheet,psum,diff,e,Bool.false_eq_true,if_false,if_true,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,
    add_zero,zero_add,one_smul,zero_smul,h,A.diag,k,r,l,r',l']
  have z : 4*a s t=0 := by rw [show (4:D)=0 by decide,zero_mul]
  linear_combination ea s + ea t + ea (s+t) + z

lemma sheet_zero (n : 3≤Fintype.card I) (s t : W) (o : om s t=0) :
    sheet (raw C) s t=0 := by
  let g := fun p : P => p.1 • s+p.2 • t
  have ad (p q) : g (p+q)=g p+g q := by
    simp only [g,Prod.fst_add,Prod.snd_add,add_smul]
    abel
  have hz : g 0=0 := by simp [g]
  let f : (P×V) →ₗ[F] W := {
    toFun := fun w => g w.1+bdry C w.2
    map_add' := by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,ad,addB]
      abel
    map_smul' := by intro c x;rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;>
      simp [hz,zeroB] }
  let K := LinearMap.ker f
  have dim : Fintype.card I≤Module.finrank F K := by
    have a := LinearMap.finrank_range_add_finrank_ker f
    have b := Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_prod,finV C] at a
    rw [show Module.finrank F P=2 by simp [P,Module.finrank_prod]] at a
    rw [show Module.finrank F W=4 by simp [P,W,Module.finrank_prod]] at b
    unfold K;omega
  have ck (x : P×V) : x∈K ↔ bdry C x.2=g x.1 := by
    change g x.1+bdry C x.2=0 ↔ _
    exact ⟨fun h=>add_left_cancel (h.trans (dbl _).symm),fun h=>by rw [h,dbl]⟩
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let j := Classical.arbitrary I
  let T := {i : I // i≠j}
  let L := T → F
  let X := fun x : K => inner C x.val.2
  have z : X 0=0 := zeroI C
  have ha (x y : K) : X (x+y)=X x+X y := addI C _ _
  have hi (x y : K) : form (X x) (X y)=0 := by
    unfold X
    rw [iForm,(ck _).mp x.property,(ck _).mp y.property]
    have h (p q : P) : om (g p) (g q)=0 := by
      have u : om t s=0 := (osym _ _).trans o
      have ay (a b c : W) : om a (b+c)=om a b+om a c := by rw [osym,addO,osym b a,osym c a]
      rcases planeCases p with rfl|rfl|rfl|rfl <;>
        rcases planeCases q with rfl|rfl|rfl|rfl <;>
        simp only [g,e,Bool.false_eq_true,if_false,if_true,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,
          one_smul,zero_smul,add_zero,zero_add,addO,ay,omSame,o,u] <;> simp [om,det]
    exact h _ _
  let v (l : L) (x y : K) := ∑ i:T,l i*det (X x i.val) (X y i.val)
  let H (l : L) : LinearMap.BilinForm F K :=
    LinearMap.mk₂ F (v l)
      (by intro x y z; simp [v,ha,add_det,mul_add,sum_add_distrib])
      (by intro c x y; rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [v,z,det])
      (by intro x y z; simp [v,ha,det_add,mul_add,sum_add_distrib])
      (by intro c x y; rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [v,z,det])
  have he (l : L) (x y : K) : H l x y=v l x y := rfl
  have e := quartic_alternating_zero_count H
    (by intro l k x y;rw [he,he,he];unfold v;rw [←sum_add_distrib];exact sum_congr rfl fun i _=>add_mul (l i) (k i) _)
    (by intro l x y;rw [he,he];unfold v;exact sum_congr rfl fun i _=>by rw [det_symm])
    (by intro l x;simp [he,v,det_self]) (n.trans dim)
    (by change Module.finrank F L < Module.finrank F K;unfold L T;rw [Module.finrank_pi,Q3798Graph.noVertex];omega)
  have test (x y : K) : (∀ l : L, H l x y=0) ↔ compat (X x) (X y) := by
    constructor
    · intro a
      have d (i) (k : i≠j) : det (X x i) (X y i)=0 := by
        let u : T := ⟨i,k⟩
        have hz := a (fun h => if h=u then 1 else 0)
        rw [he] at hz
        unfold v at hz
        rw [sum_eq_single u (by intro f _ ne;simp [ne]) (by simp)] at hz
        simpa [u] using hz
      intro i
      by_cases p : i=j
      · subst i
        have iso := hi x y
        rw [form,sum_eq_single j (fun i _ hi => d i hi) (by simp)] at iso
        exact iso
      exact d i p
    intro b l
    rw [he]
    exact sum_eq_zero fun i _ => by rw [b i.val,mul_zero]
  simp_rw [test] at e
  have sub (r : P×V → ℕ) :
      (∑ x : K, r x.val)=∑ x : P×V, if bdry C x.2=g x.1 then r x else 0 := by
    rw [←sum_filter]
    apply sum_bij (fun x _ => x.val)
    · exact fun x _ => mem_filter.mpr ⟨mem_univ _,(ck _).mp x.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      exact ⟨⟨x,(ck _).mpr (mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
    · intros;rfl
  have innerS (x : K) := sub (fun y => if compat (X x) (inner C y.2) then 1 else 0)
  conv at e => rhs;enter [2,x];rw [show (∑ y : K,if compat (X x) (X y) then 1 else (0:ℕ))=_ from innerS x]
  dsimp only [X] at e
  rw [sub (fun x => ∑ y : P×V, if bdry C y.2=g y.1 then
    (if compat (inner C x.2) (inner C y.2) then 1 else 0) else 0)] at e
  rw [←ZMod.natCast_eq_zero_iff] at e
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Fintype.sum_prod_type (α₁:=P) (α₂:=V)] at e
  unfold sheet raw tab
  refine Eq.trans ?_ e
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : bdry C x=g p
  · simp [g] at hx
    simp [hx,g,ite_and]
  simp [g] at hx
  simp [hx,g]

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  (C : Code (I ⊕ Bool) V)

def twist (x y : P) (s : W) : W := (s.1 + det s.2 y • x,s.2 + det s.1 x • y)

lemma twist0 (s : W) : twist 0 0 s=s := by simp [twist]
lemma twice_twist (x y : P) (s : W) : twist x y (twist x y s)=s := by decide +revert

lemma twistDet (x y : P) (s t : W) : det (twist x y s).1 (twist x y t).1 =
    det s.1 t.1 + (det s.1 x*det t.2 y + det t.1 x*det s.2 y) := by
  unfold twist det
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring_nf
  simp [show (2:F)=0 by decide]

lemma twistSym (x y : P) (s t : W) : om (twist x y s) (twist x y t)=om s t := by
  have eq : det (twist x y s).2 (twist x y t).2 =
      det s.2 t.2 + (det s.2 y*det t.1 x + det t.2 y*det s.1 x) :=
    twistDet y x s.swap t.swap
  rw [om,twistDet,eq,mul_comm (det s.2 y),mul_comm (det t.2 y),
    add_comm (det t.1 x * _),add_add_add_comm,dbl,add_zero]
  rfl

lemma twistAdd (x y : P) (s t : W) :
    twist x y (s+t)=twist x y s+twist x y t := by
  simp only [twist,Prod.fst_add,Prod.snd_add,add_det,add_smul,Prod.mk_add_mk]
  congr 1 <;> abel

def changed (x y : P) : Code (I ⊕ Bool) V where
  X := fun v => Sum.elim (inner C v) (fun j =>
    if j then (twist x y (bdry C v)).2 else (twist x y (bdry C v)).1)
  ad := by
    intro u v;funext i
    rcases i with i|(_|_) <;> simp [addI,addB,twistAdd]
  inj := by
    intro u v h
    have k : twist x y (bdry C u)=twist x y (bdry C v) :=
      Prod.ext (congrFun h (.inr false)) (congrFun h (.inr true))
    have r : bdry C u=bdry C v := by
      rw [←twice_twist x y (bdry C u),k,twice_twist]
    apply C.inj
    funext i
    rcases i with i|(_|_)
    · exact congrFun h (.inl i)
    · exact congrArg Prod.fst r
    · exact congrArg Prod.snd r
  size := C.size
  iso := by
    intro u v
    rw [form,Fintype.sum_sum_type,Fintype.sum_bool,add_comm (det _ _ : F)]
    change form (inner C u) (inner C v) +
      om (twist x y (bdry C u)) (twist x y (bdry C v))=0
    rw [twistSym,iForm,dbl]

def openGate (x y : P) (t u : W) : D :=
  if det (twist x y t).1 (twist x y u).1=0 then 1 else 0
def flatGate (x y : P) (j : Bool) (t u : W) : D :=
  let h := fun t : W => if j then (twist x y t).2 else (twist x y t).1
  if h t=0 ∧ h u=0 then 1 else 0

lemma cg (x y : P) (u v : V) :
    compat ((changed C x y).X u) ((changed C x y).X v) ↔
      compat (inner C u) (inner C v) ∧ openGate x y (bdry C u) (bdry C v)=1 := by
  constructor
  · intro h
    refine ⟨fun i=>h (.inl i),?_⟩
    exact if_pos (h (.inr false))
  rintro ⟨h,g⟩
  have z : det (twist x y (bdry C u)).1 (twist x y (bdry C v)).1=0 := by
    unfold openGate at g
    split at g
    · assumption
    exact ((by decide : (0:D)≠1) g).elim
  rintro (i|(_|_))
  · exact h i
  · exact z
  have r := (twistSym x y _ _).trans (iZero C h)
  rw [om,z,zero_add] at r
  exact r

lemma atInner (x y : P) (i : I) :
    mass (changed C x y) (.inl i)=join (rooted C i) (openGate x y) := by
  rw [rooted,tab_sum,mass]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : inner C u i=0
  · rw [if_pos (show (changed C x y).X u (.inl i)=0 from h)]
    unfold bucket
    refine sum_congr rfl fun v _ => ?_
    rw [cg]
    have eq : (changed C x y).X v (.inl i)=inner C v i := rfl
    simp only [eq,openGate]
    split_ifs <;> first | rfl | tauto | grind
  rw [if_neg (show (changed C x y).X u (.inl i)≠0 from h)]
  simp [h]

lemma atOuter (x y : P) (j : Bool) :
    mass (changed C x y) (.inr j)=join (raw C) (flatGate x y j) := by
  rw [raw,tab_sum,mass]
  refine sum_congr rfl fun u _ => ?_
  let f := fun w => if j then (twist x y (bdry C w)).2 else (twist x y (bdry C w)).1
  by_cases h : f u=0
  · rw [if_pos (show (changed C x y).X u (.inr j)=0 from h)]
    unfold bucket
    refine sum_congr rfl fun v _ => ?_
    have e : f v=0 → compat (inner C u) (inner C v) →
        compat ((changed C x y).X u) ((changed C x y).X v) := by
      intro g t
      rw [cg]
      refine ⟨t,if_pos ?_⟩
      cases j
      · simp [f] at g;simp [g,det]
      simp [f] at g
      have r := (twistSym x y _ _).trans (iZero C t)
      simpa [om,g,det] using r
    change (if f v=0 ∧ compat _ _ then (1:D) else 0) =
      (if _ then (if f u=0 ∧ f v=0 then 1 else 0) else 0)
    split_ifs <;> first | rfl | grind [cg]
  rw [if_neg (show (changed C x y).X u (.inr j)≠0 from h)]
  simp [flatGate,f] at h ⊢
  simp [h]

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  (C : Code (I ⊕ Bool) V)

def axis (x y : P) (j : Bool) (p : P) : W :=
  twist x y (if j then hor p else ver p)

lemma axis_om (x y p q : P) (j : Bool) :
    om (axis x y j p) (axis x y j q)=det p q := by
  unfold axis
  rw [twistSym]
  cases j <;> simp [hor,ver,om,det]

lemma gate_sheet (a : Table) (x y : P) (j : Bool) :
    join a (flatGate x y j) = sheet a (axis x y j (e true)) (axis x y j (e false)) := by
  let h := fun t : W=>if j then (twist x y t).2 else (twist x y t).1
  let k := fun t : W=>if j then (twist x y t).1 else (twist x y t).2
  have gate (f : W→D) : (∑ s,if h s=0 then f s else 0)=∑ p,f (axis x y j p) := by
    rw [←sum_filter]
    symm
    apply sum_bij (fun p _=>axis x y j p)
    · intro p _
      rw [mem_filter]
      refine ⟨mem_univ _,?_⟩
      simp only [h,axis,twice_twist]
      cases j <;> rfl
    · intro p _ q _ z
      have g := congrArg (twist x y) z
      simp only [axis,twice_twist] at g
      cases j <;> simp [hor,ver] at g <;> exact g
    · intro t ht
      refine ⟨k t,mem_univ _,?_⟩
      have z := (mem_filter.mp ht).2
      have e : (if j then hor (k t) else ver (k t))=twist x y t := by
        cases j <;> simp [h] at z <;> simp [k,hor,ver,←z]
      unfold axis
      rw [e,twice_twist]
    · intros;rfl
  have u (s : W) : (∑ t,a s t*flatGate x y j s t)=
      if h s=0 then ∑ p, a s (axis x y j p) else 0 := by
    change (∑ t,a s t*(if h s=0 ∧ h t=0 then 1 else 0))=_
    by_cases z : h s=0
    · simp only [z,true_and,mul_ite,mul_one,mul_zero,if_true]
      exact gate (a s)
    simp [z]
  have ax (p : P) :
      p.1 • axis x y j (e true)+p.2 • axis x y j (e false)=axis x y j p := by
    have ad (p q : P) : axis x y j (p+q)=axis x y j p+axis x y j q := by
      cases j <;> simp [axis,←twistAdd,hor,ver]
    have z : axis x y j 0=0 := by simp [axis,hor,ver,twist,det]
    rcases planeCases p with rfl|rfl|rfl|rfl <;>
      simp only [ad,z,e,Bool.false_eq_true,if_false,if_true,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,
        add_zero,zero_add,zero_smul,one_smul] <;> first | rfl | rw [add_comm]
  unfold join sheet
  simp_rw [u,ax]
  exact gate (fun s=>∑ p,a s (axis x y j p))

lemma outer_formula (n : 3≤Fintype.card I) (x y : P) (j : Bool) :
    mass (changed C x y) (.inr j)=
      diff (q0 C) (axis x y j (e true)) (axis x y j (e false)) := by
  rw [atOuter,gate_sheet,sheet_sum (pair_raw C) (q_even C n),
    (pair_raw C).supp _ _ (by rw [axis_om];decide),mul_zero,add_zero]
  rfl

def shoreProfile (n : 3≤Fintype.card I) : Profile (raw C) where
  toPairTable := pair_raw C
  q := q0 C
  evenQ := q_even C n
  lin := q_lin C n
  dval := by
    intro s t h
    have v := sheet_zero C n s t h
    rw [sheet_sum (pair_raw C) (q_even C n)] at v
    have k : ∀ u w:D,u+2*w=0→2*w=u := by decide
    exact k _ _ v
  trace := by
    have sz : 5≤Fintype.card (I ⊕ Bool) := by rw [Fintype.card_sum,Fintype.card_bool];omega
    have z := masses (changed C 0 0) sz (.inr true) (.inr false)
    rw [outer_formula C n,outer_formula C n] at z
    simpa only [axis,twist0,if_true,Bool.false_eq_true,if_false,diff,
      add_comm (hor (e true)) (hor (e false)),add_comm (ver (e true)) (ver (e false)),
      add_right_comm (q0 C 0) (q0 C (hor (e true))) (q0 C (hor (e false))),
      add_right_comm (q0 C 0) (q0 C (ver (e true))) (q0 C (ver (e false)))] using z

lemma gate_diff (r : Table) (R : PairTable r) (x y : P) :
    join r (test x y) = join r (openGate x y) - join r (openGate 0 0) := by
  have sy (p q : P) (s t : W) : openGate p q s t=openGate p q t s := by
    unfold openGate
    rw [det_symm]
  unfold join
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  refine paired (a:=fun s t=>r s t*test x y s t)
    (b:=fun s t=>r s t*openGate x y s t-r s t*openGate 0 0 s t) ?_ ?_ ?_ ?_
  · intro s t; rw [R.flip s t,testFlip _ _ s t]
  · intro s t; rw [R.flip s t,sy _ _ s t,sy _ _ s t]
  · intro s t
    have k : ∀ a b:F, ∀ z:D, 2*(z*(if b=0 then 0 else 1))=
        2*(z*(if a+b=0 then 1 else 0)-z*(if a=0 then 1 else 0)) := by decide
    unfold openGate test
    rw [twist0,twist0,twistDet]
    exact k _ _ _
  simp [testDiag,openGate,det_self]

lemma mixed_value (n : 3≤Fintype.card I) (i : I) (x y : P) :
    join (rooted C i) (test x y)=diff (q0 C) (hor x) (ver y) := by
  have sz : 5≤Fintype.card (I ⊕ Bool) := by rw [Fintype.card_sum,Fintype.card_bool];omega
  have r (p q : P) : join (rooted C i) (openGate p q)=
      diff (q0 C) (axis p q true (e true)) (axis p q true (e false)) := by
    rw [←atInner,masses _ sz (.inl i) (.inr true),outer_formula C n]
  rw [gate_diff _ (pair_rooted C i),r,r]
  let A := shoreProfile C n
  have ht (s t : W) : diff (q0 C) s t=diff A.q s t := rfl
  have ax (p : P) : axis x y true p=hor p+ver (det p x • y) := by
    simp [axis,hor,ver,twist,det]
  have h0 (p : P) : axis 0 0 true p=hor p := by simp [axis,twist0]
  rw [ax,ax,h0,h0,ht,ht,ht]
  have c (p : W) : diff A.q 0 p=0 := (A.symm _ _).trans (A.zero _)
  rcases planeCases x with rfl|rfl|rfl|rfl <;>
    simp only [show hor (e false+e true)=hor (e false)+hor (e true) by simp [hor],
      show hor 0=0 by rfl, show ver 0=0 by rfl,
      show det (e false) (e true)=1 by decide,show det (e true) (e false)=1 by decide,
      det_add,det_self,show ∀ v:P,det v 0=0 by decide,zero_add,add_zero,
      zero_smul,one_smul,A.lin,A.linL,A.diagonal,c,A.zero,
      A.symm (ver y) (hor (e false))] <;> abel

end
end Q3798Join

open Q3798Fourier Q3798Plane Q3798Join in
theorem quartic_two_plane_gluing {I J V U : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype V] [AddCommGroup V] [Module F V]
    [Fintype U] [AddCommGroup U] [Module F U]
    (C : Code (I ⊕ Bool) V) (R : Code (J ⊕ Bool) U)
    (n : 3 ≤ Fintype.card I) (m : 3 ≤ Fintype.card J) (i : I) :
    join (rooted C i) (raw R)=join (lineSum (raw C)) (raw R) := by
  exact quartic_four_bit_boundary_transfer _ _ _ (shoreProfile C n) (shoreProfile R m)
    (pair_rooted C i) (q_low C R n m i) (mixed_value C n i)
