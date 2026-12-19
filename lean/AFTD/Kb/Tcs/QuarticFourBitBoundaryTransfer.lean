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
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Supp
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# quartic_four_bit_boundary_transfer

Topic: graphs   Node: 9c5ab468dbfa

Provenance: helper lemma. OP-3798, derived here by splitting the six edges into two triples. Compare the edge-pair parity theorem https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 and the earlier three-deletion congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ .

In the direct sum W of two binary symplectic planes take tables a,b,r on W squared over the integers modulo four. Assume a,b have Profile witnesses A,B and r satisfies the PairTable conditions, namely symmetry, invariance under adding one argument to the other, and support on orthogonal pairs. Suppose the inner product of the zero columns of r and b is zero, and for every x,y in the binary plane the inner product of r with test x y equals the mixed second difference of A.q at the horizontal x and vertical y. Then the inner product of r with b is the inner product of lineSum a with b. Here lineSum sums the restrictions of a where both first components lie on a given line of the first plane, over the three lines.
-/

set_option maxHeartbeats 5200000
set_option maxRecDepth 4200
namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

abbrev W := P × P
abbrev Table := W → W → D
def om (s t : W) : F := det s.1 t.1 + det s.2 t.2
def join (a b : Table) : D := ∑ s, ∑ t, a s t*b s t
def test (x y : P) (s t : W) : D :=
  if det s.1 x*det t.2 y + det t.1 x*det s.2 y = 0 then 0 else 1
def splitPart (a : Table) (s t : W) : D :=
  if det s.1 t.1=0 then a s t else 0

def diff (q : W → D) (s t : W) : D := q 0 + q s + q t + q (s+t)
def e (i : Bool) : P := if i then (1,0) else (0,1)
def hor (p : P) : W := (p,0)
def ver (p : P) : W := (0,p)

structure PairTable (a : Table) : Prop where
  flip : ∀ s t, a s t=a t s
  shift : ∀ s t, a s (t+s)=a s t
  supp : ∀ s t, om s t≠0 → a s t=0

structure Profile (a : Table) extends PairTable a where
  q : W → D
  evenQ : ∀ s, 2*q s=0
  lin : ∀ s t u, diff q s (t+u)=diff q s t+diff q s u
  dval : ∀ s t, om s t=0 → 2*a s t=diff q s t
  trace : diff q (hor (e false)) (hor (e true))=diff q (ver (e false)) (ver (e true))

lemma PairTable.diag {a : Table} (A : PairTable a) (s : W) : a s s=a s 0 := by
  simpa using A.shift s 0

lemma testFlip (x y : P) (s t : W) : test x y s t=test x y t s := by
  unfold test
  rw [add_comm]
lemma testDiag (x y : P) (s : W) : test x y s s=0 := by simp [test,dbl]
lemma omSame (s : W) : om s s=0 := by simp [om,det_self]

lemma vanish (a : Table) (flip : ∀ s t,a s t=a t s)
    (ev : ∀ s t,2*a s t=0) :
    (∑ s,∑ t,a s t)=∑ s,a s s := by
  let b := fun s t => if s=t then (0:D) else a s t
  have z : (∑ s,∑ t,b s t)=0 := by
    rw [←Fintype.sum_prod_type']
    apply sum_involution (fun u _ => Prod.swap u)
    · rintro ⟨s,t⟩ _
      simp only [Prod.swap,b]
      by_cases h : s=t
      · subst t;simp
      simp only [if_neg h,if_neg (Ne.symm h),←flip s t,←two_mul,ev]
    · rintro ⟨s,t⟩ _ h k
      simp only [Prod.swap,Prod.mk.injEq] at k
      simp [b,k.1] at h
    · intros;exact mem_univ _
    · intros;rfl
  have g (s : W) : (∑ t,a s t)=(∑ t,b s t)+a s s := by
    have p : a s s=∑ t : W, if s=t then a s t else 0 := by simp
    conv => rhs;rhs;rw [p]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun t _ => by by_cases h:s=t <;> simp [b,h])
  simp_rw [g]
  rw [sum_add_distrib,z,zero_add]

lemma paired {a b : Table} (ha : ∀ s t,a s t=a t s) (hb : ∀ s t,b s t=b t s)
    (he : ∀ s t,2*a s t=2*b s t) (hd : ∑ s,a s s=∑ s,b s s) :
    (∑ s,∑ t,a s t)=∑ s,∑ t,b s t := by
  have g := vanish (fun s t => a s t-b s t)
    (fun s t => by rw [ha s t,hb s t]) (fun s t => by rw [mul_sub,he s t,sub_self])
  simp only [sum_sub_distrib,hd,sub_self,sub_eq_zero] at g
  exact g

variable {a : Table} (A : Profile a)
lemma Profile.symm (s t : W) : diff A.q s t=diff A.q t s := by
  unfold diff
  rw [add_comm t s]
  abel
lemma Profile.double (s t : W) : 2 * diff A.q s t=0 := by simp [diff,mul_add,A.evenQ]
lemma Profile.zero (s : W) : diff A.q s 0=0 := by
  simp only [diff,add_zero]
  have g := A.evenQ s
  have h := A.evenQ 0
  rw [show A.q 0+A.q s+A.q 0+A.q s=2*A.q 0+2*A.q s by ring,h,g,add_zero]
lemma Profile.diagonal (s : W) : diff A.q s s=0 := by
  unfold diff
  rw [dbl]
  have g := A.evenQ s
  have h := A.evenQ 0
  rw [show A.q 0+A.q s+A.q s+A.q 0=2*A.q 0+2*A.q s by ring,h,g,add_zero]
lemma Profile.linL (s t u : W) : diff A.q (s+t) u=diff A.q s u+diff A.q t u := by
  rw [A.symm,A.lin,A.symm u s,A.symm u t]
include A in
lemma Profile.even0 (s : W) : 2 * a s 0=0 := by
  rw [A.dval _ _ (by simp [om,det]),A.zero]

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

variable {a : Table} (A : Profile a)
lemma planeCases (p : P) : p=0 ∨ p=e false ∨ p=e true ∨ p=e false + e true :=
  (by decide : ∀ p:P, p=0 ∨ p=e false ∨ p=e true ∨ p=e false + e true) p

lemma crossRep (m : P → P → D)
    (l : ∀ u v t, m (u+v) t=m u t+m v t)
    (r : ∀ t u v, m t (u+v)=m t u+m t v) (p q : P) :
    (∑ i : Bool,∑ j : Bool,
      if det p (e (!i))*det q (e (!j))=0 then 0 else m (e i) (e j))=m p q := by
  have z (u : P) : m 0 u=0 := by
    have t := l 0 0 u
    rw [zero_add] at t
    exact (add_left_cancel (t.symm.trans (add_zero _).symm))
  have h (u : P) : m u 0=0 := by
    have t := r u 0 0
    rw [zero_add] at t
    exact (add_left_cancel (t.symm.trans (add_zero _).symm))
  rcases planeCases p with rfl|rfl|rfl|rfl <;>
    rcases planeCases q with rfl|rfl|rfl|rfl <;>
    simp only [Fintype.sum_bool,l,r,z,h] <;>
    norm_num [e,det, show (2:F)=0 by decide] <;> abel

lemma pickAdd (a b : F) (v : D) (z : 2*v=0) :
    (if a+b=0 then 0 else v)=(if a=0 then 0 else v)+(if b=0 then 0 else v) :=
  (by decide : ∀ a b : F, ∀ v : D, 2*v=0 →
    (if a+b=0 then 0 else v)=(if a=0 then 0 else v)+(if b=0 then 0 else v)) _ _ _ z

lemma diagRep (m : P → P → D) (h : ∀ u,m u u=0)
    (symm : ∀ u v, m u v=m v u) (r : ∀ t u v,m t (u+v)=m t u+m t v) (p q : P) :
    m p q=if det p q=0 then 0 else m (e false) (e true) := by
  have z (u : P) : m u 0=0 := by
    have t := r u 0 0
    rw [zero_add] at t
    exact (add_left_cancel (t.symm.trans (add_zero _).symm))
  have z' (u : P) : m 0 u=0 := by rw [symm,z]
  have l (u v t : P) : m (u+v) t=m u t+m v t := by
    rw [symm,r,symm t u,symm t v]
  rcases planeCases p with rfl|rfl|rfl|rfl <;>
    rcases planeCases q with rfl|rfl|rfl|rfl <;>
    first | (rw [h];simp [det_self]) | ((try simp only [r,l,h,z,z',symm (e true) (e false)]);norm_num [e,det])

def coeff (A : Profile a) (i j : Bool) : D := a (hor (e i)) (ver (e j))

def mix (A : Profile a) : Table :=
  fun s t => ∑ i : Bool,∑ j : Bool,coeff A i j*test (e (!i)) (e (!j)) s t

lemma mixSymm (s t : W) : mix A s t=mix A t s := by simp only [mix,testFlip _ _ s t]
lemma mixDiag (s : W) : mix A s s=0 := by simp [mix,testDiag]

lemma Profile.pair (s t : W) (h : om s t=0) : 2*a s t=2*mix A s t := by
  rw [A.dval _ _ h]
  let B := diff A.q
  have a1 (u v : P) : hor (u+v)=hor u + hor v := by simp [hor]
  have a2 (u v : P) : ver (u+v)=ver u + ver v := by simp [ver]
  have d (p q : P) : B (hor p) (hor q)=
      if det p q=0 then 0 else B (hor (e false)) (hor (e true)) :=
    diagRep (fun p q => B (hor p) (hor q)) (fun u => A.diagonal _)
      (fun _ _ => A.symm _ _) (fun _ _ _ => by simp only [a1,B,A.lin]) p q
  have d' (p q : P) : B (ver p) (ver q)=
      if det p q=0 then 0 else B (ver (e false)) (ver (e true)) :=
    diagRep (fun p q => B (ver p) (ver q)) (fun u => A.diagonal _)
      (fun _ _ => A.symm _ _) (fun _ _ _ => by simp only [a2,B,A.lin]) p q
  have k : det s.1 t.1=det s.2 t.2 := add_right_cancel (h.trans (dbl _).symm)
  have u : B s t=B (hor s.1) (ver t.2)+B (hor t.1) (ver s.2) := by
    have cut (z : W) : z=hor z.1+ver z.2 := by ext <;> simp [hor,ver]
    have az := A.double (ver (e false)) (ver (e true))
    rw [two_mul] at az
    calc
      _ = B (hor s.1+ver s.2) (hor t.1+ver t.2) :=
        congrArg₂ B (cut s) (cut t)
      _ = _ := by
        dsimp [B] at *
        rw [A.linL,A.lin,A.lin,d,d',k,A.trace,A.symm (ver s.2) (hor t.1)]
        split
        · abel
        · linear_combination az
  have cross (p q : P) :
      (∑ i : Bool,∑ j : Bool,
       if det p (e (!i))*det q (e (!j))=0 then 0 else 2*coeff A i j)=
        B (hor p) (ver q) := by
    have cc (i j : Bool) : 2*coeff A i j=B (hor (e i)) (ver (e j)) :=
      A.dval _ _ (by simp [hor,ver,om,det])
    simp_rw [cc]
    exact crossRep (fun p q => B (hor p) (ver q))
      (fun _ _ _ => by simp only [a1,B,A.linL])
      (fun _ _ _ => by simp only [a2,B,A.lin]) _ _
  change B s t=_
  rw [u,←cross,←cross,←sum_add_distrib]
  simp only [mix,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [test,mul_ite,mul_zero,mul_one]
  exact (pickAdd _ _ _ (by ring_nf; simp [show (4:D)=0 by decide])).symm

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

variable {a b u : Table}

lemma joinTest (b : Table) (A : Profile a) :
    join b (mix A) =
      ∑ i : Bool,∑ j : Bool, coeff A i j * join b (test (e (!i)) (e (!j))) := by
  simp only [join,mix,Fintype.sum_bool,mul_sum,sum_add_distrib]
  simp only [mul_add,sum_add_distrib,mul_left_comm]

lemma joinMix (A : Profile a) (flip : ∀ s t,b s t=b t s)
    (orth : ∀ s t,om s t≠0 → b s t=0) (low : ∑ s,b s s*a s s=0) :
    join b a=join b (mix A) := by
  refine paired (a:=fun s t=>b s t*a s t) (b:=fun s t=>b s t*mix A s t)
    (fun s t => by rw [flip s t,A.flip s t])
    (fun s t => by rw [flip s t,mixSymm A s t]) ?_ ?_
  · intro s t
    by_cases h : om s t=0
    · rw [mul_left_comm, A.pair _ _ h,mul_left_comm]
    simp [orth s t h]
  · simp [low,mixDiag]

lemma splitMix (A : Profile a) (B : Profile b) :
    join (splitPart a) b=join (splitPart a) (mix B) := by
  refine joinMix B ?_ ?_ ?_
  · intro s t
    unfold splitPart
    rw [A.flip s t,det_symm]
  · intro s t h
    simp [splitPart,A.supp s t h]
  · refine sum_eq_zero fun s _ => ?_
    simp only [splitPart,det_self,if_true,A.toPairTable.diag,B.toPairTable.diag]
    exact (by decide : ∀ x y : D,2*x=0 → 2*y=0 → x*y=0) _ _ (A.even0 _) (B.even0 _)

def box (x y : P) (s t : W) : D :=
  if s.2=0 ∧ t.1=0 ∧ det s.1 x≠0 ∧ det t.2 y≠0 then 1 else 0

lemma test_boxes (x y : P) (s t : W) :
    (if det s.1 t.1=0 ∧ det s.2 t.2=0 then test x y s t else 0) =
      box x y s t + box x y t s + box x y s (t+s) + box x y t (s+t) +
      box x y (s+t) s + box x y (t+s) t := by
  revert x y s t
  decide +kernel

lemma box_total {a : Table} (A : PairTable a) (x y : P) :
    join (splitPart a) (test x y)=2*join a (box x y) := by
  have r (f : Table) : join a (fun s t => f t s)=join a f := by
    unfold join
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [A.flip]
  have p (f : Table) : join a (fun s t => f s (t+s))=join a f := by
    unfold join
    refine sum_congr rfl fun s _ => ?_
    conv => rhs;rw [←Equiv.sum_comp (Equiv.addRight s)]
    simp only [Equiv.coe_addRight,A.shift]
  let f := box x y
  let R := fun g : Table => fun s t => g t s
  let T := fun g : Table => fun s t => g s (t+s)
  have u : join (splitPart a) (test x y) = join a f + join a (R f) +
      join a (T f) + join a (R (T f)) + join a (T (R f)) + join a (R (T (R f))) := by
    simp only [join,←sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    have d : splitPart a s t * test x y s t =
        a s t * (if det s.1 t.1=0 ∧ det s.2 t.2=0 then test x y s t else 0) := by
      by_cases h : om s t=0
      · have eq : det s.1 t.1 = det s.2 t.2 := add_right_cancel (h.trans (dbl _).symm)
        simp [splitPart,eq,ite_mul]
      simp [splitPart,A.supp _ _ h]
    rw [d,test_boxes]
    simp only [mul_add,R,T,f,add_comm t s]
  dsimp only [R,T] at u
  rw [u,r f,p f,r (fun s t => f s (t+s)),p f,p (fun s t => f t s),r f,
    r (fun s t => f (t+s) s),p (fun s t => f t s),r f]
  exact (by decide : ∀ v:D,v+v+v+v+v+v=2*v) _

lemma planeSum (g : P → D) (h : ∀ x y,g (x+y)=g x+g y) (x : P) :
    (∑ p : P, if det p x≠0 then g p else 0)=g x := by
  have t : ∑ p : P, (if det p x≠0 then g p else 0)=
      ∑ p ∈ ({0,e false,e true,e false+e true}:Finset P), if det p x≠0 then g p else 0 := by
    rw [show ({0,e false,e true,e false+e true}:Finset P)=univ by decide]
  have z (y : P) : g y+g y=0 := by
    have u := h 0 0
    rw [zero_add] at u
    have k : g 0=0 := add_left_cancel (u.symm.trans (add_zero _).symm)
    rw [←h,dbl,k]
  rw [t]
  simp only [sum_insert (by decide : (0:P)∉({e false,e true,e false+e true}:Finset P)),
    sum_insert (by decide : e false∉({e true,e false+e true}:Finset P)),
    sum_insert (by decide : e true∉({e false+e true}:Finset P)),sum_singleton]
  have k : g 0=0 := by simpa only [dbl] using ((h 0 0).trans (z _))
  rcases planeCases x with rfl|rfl|rfl|rfl <;>
    simp only [h,k] <;> norm_num [e,det,show (2:F)=0 by decide] <;>
    first | rw [←add_assoc, z,zero_add] | (rw [add_left_comm,z,add_zero]) | exact fun t => (t (by decide)).elim | abel

lemma splitTest (A : Profile a) (x y : P) :
    join (splitPart a) (test x y)=diff A.q (hor x) (ver y) := by
  rw [box_total A.toPairTable,join,mul_sum]
  have g : (∑ p : P, if det p x≠0 then
        ∑ q : P, if det q y≠0 then diff A.q (hor p) (ver q) else 0 else 0) =
      diff A.q (hor x) (ver y) := by
    have k (p : P) : (∑ q : P, if det q y≠0 then diff A.q (hor p) (ver q) else 0)=
        diff A.q (hor p) (ver y) := by
      exact planeSum (fun q => diff A.q (hor p) (ver q))
        (fun s t => by rw [show ver (s+t)=ver s+ver t by simp [ver],A.lin]) y
    simp_rw [k]
    exact planeSum (fun p => diff A.q (hor p) (ver y))
      (fun s t => by rw [show hor (s+t)=hor s+hor t by simp [hor],A.linL]) x
  rw [←g,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single 0]
  · by_cases h : det p x=0
    · simp [box,h]
    rw [if_pos h,mul_sum,Fintype.sum_prod_type,sum_eq_single 0]
    · refine sum_congr rfl fun q _ => ?_
      by_cases z : det q y=0
      · simp [box,z]
      simp only [box,ne_eq,h,z,and_self,not_false_eq_true,if_true,mul_one]
      exact A.dval _ _ (by simp [om,det])
    · intro b _ nb
      simp [box,nb]
    simp
  · intro b _ nb
    simp [box,nb]
  simp

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

def lineSum (a : Table) (s t : W) : D :=
  (if s.1.1=0 ∧ t.1.1=0 then a s t else 0) +
  (if s.1.2=0 ∧ t.1.2=0 then a s t else 0) +
  (if s.1.1=s.1.2 ∧ t.1.1=t.1.2 then a s t else 0)

lemma linesPair {a b : Table} (A : Profile a) (B : Profile b) :
    join (lineSum a) b=join (splitPart a) b := by
  refine paired (a:=fun s t=>lineSum a s t*b s t) (b:=fun s t=>splitPart a s t*b s t)
    ?_ ?_ ?_ ?_
  · intro s t
    unfold lineSum
    simp only [A.flip s t,B.flip s t,and_comm]
  · intro s t
    simp only [splitPart,A.flip s t,B.flip s t,det_symm s.1 t.1]
  · intro s t
    have k (x y : P) (d r : D) :
        2*(((if x.1=0 ∧ y.1=0 then d else 0)+(if x.2=0 ∧ y.2=0 then d else 0)+
          (if x.1=x.2 ∧ y.1=y.2 then d else 0))*r)=2*((if det x y=0 then d else 0)*r) :=
      by decide +revert
    exact k s.1 t.1 (a s t) (b s t)
  · refine sum_congr rfl fun s _ => ?_
    have z : a s s*b s s=0 := by
      rw [A.toPairTable.diag,B.toPairTable.diag]
      exact (by decide : ∀ x y : D,2*x=0 → 2*y=0 → x*y=0) _ _ (A.even0 _) (B.even0 _)
    simp [lineSum,splitPart,add_mul,ite_mul,z]


end
end Q3798Join

open Q3798Join Q3798Plane in
open Finset in
theorem quartic_four_bit_boundary_transfer (a b r : Table)
    (A : Profile a) (B : Profile b) (R : PairTable r)
    (low : ∑ s,r s 0*b s 0=0)
    (mixed : ∀ x y : P,join r (test x y)=diff A.q (hor x) (ver y)) :
    join r b=join (lineSum a) b := by
  have h : ∑ s,r s s*b s s=0 := by simp_rw [R.diag,B.toPairTable.diag];exact low
  rw [linesPair A B,joinMix B R.flip R.supp h,splitMix A B,joinTest,joinTest]
  simp only [mixed,splitTest A]
