import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinaryPeriodicProductCorner
import AFTD.Kb.NumberTheory.BinaryPeriodicWordOperator
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Physics.SpaceZeroApply
import AFTD.Kb.Physics.SpaceAddApply
import AFTD.Kb.Physics.SpaceSmulApply
import AFTD.Kb.Physics.SpaceSubApply
import AFTD.Kb.Physics.Space
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_moment_doubling

Topic: elementary_number_theory   Node: 5b84982d477b

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Iterations of the parity split for the inverse corner of the half-filter.

Take a finite family of unshifted half-filter matrices at orders N and their doubles over the integers modulo 2^(p+1), all with unit determinant. In each matrix choose a coordinate i and observe the ith coordinate of the ith inverse column after a word of inverse times ordinary Hankel shifts zero and one. If a fixed linear combination of these observations is divisible by 2^(e+word length) with prescribed binary leading coefficients, the same holds at orders 2N with coordinates 2i and the coefficients transformed by BinaryMoment.step.
-/

namespace DiatomicBatch
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400
abbrev Bits := BinaryMoment.Data
variable {p k e : ℕ} {a b : Z p} {u v : ZMod 2}
def Bit (k : ℕ) (a : Z p) (u : ZMod 2) := ∃ t : Z p, a=2^k*t ∧ low p t=u
lemma Bit.plus (ha : Bit k a u) (hb : Bit k b v) : Bit k (a+b) (u+v) := by
  obtain ⟨x,rfl,rfl⟩:=ha
  obtain ⟨y,rfl,rfl⟩:=hb
  exact ⟨x+y,mul_add _ _ _ |>.symm,map_add _ _ _⟩
lemma Bit.minus (ha : Bit k a u) (hb : Bit k b v) : Bit k (a-b) (u+v) := by
  obtain ⟨x,rfl,rfl⟩:=ha
  obtain ⟨y,rfl,rfl⟩:=hb
  refine ⟨x-y,(mul_sub _ _ _).symm,?_⟩
  rw [map_sub,sub_eq_add_neg,show -(low p y)=low p y from neg_eq_iff_add_eq_zero.mpr (BinaryCorner.twice _)]
lemma Bit.dbl (ha : Bit k a u) : Bit (k+1) (2*a) u := by
  obtain ⟨x,rfl,rfl⟩:=ha
  exact ⟨x,by rw [pow_succ' (2:Z p) k,mul_assoc],rfl⟩
lemma Bit.down (ha : Bit (k+1) a u) : Bit k a 0 := by
  obtain ⟨x,rfl,_⟩:=ha
  refine ⟨2*x,by rw [←mul_assoc,←pow_succ],?_⟩
  rw [map_mul,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul]
lemma Bit.promote (ha : Bit k a 0) : ∃ v, Bit (k+1) a v := by
  obtain ⟨x,rfl,h⟩:=ha
  obtain ⟨y,rfl⟩:=evenVal h
  exact ⟨_,y,by rw [pow_succ (2:Z p) k,mul_assoc],rfl⟩
lemma zeroPow (p k : ℕ) (hk : p+1≤k) : (2:Z p)^k=0 := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [pow_add,show (2:Z p)^(p+1)=0 by exact_mod_cast (ZMod.natCast_self (2^(p+1))),zero_mul]
lemma Bit.finish (ha : Bit k a u) (hk : p+1≤k) : a=0 := by
  obtain ⟨x,rfl,_⟩:=ha
  rw [zeroPow p k hk,zero_mul]
lemma Bit.any (ha : Bit k a u) (hk : p+1≤k) : Bit k a v := by
  refine ⟨v.val,?_,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  rw [ha.finish hk,zeroPow p k hk,zero_mul]

variable {ι : Type} {n : ι → ℕ}
abbrev Space (p : ℕ) (n : ι → ℕ) := ∀ t, V p (n t)
abbrev Index (n : ι → ℕ) := ∀ t, Fin (n t)
abbrev Weight (p : ℕ) (ι : Type) := (ι → Z p) →ₗ[Z p] Z p
abbrev twice (n : ι → ℕ) := fun t => 2*n t
def See (L : Weight p ι) (i : Index n) (e : ℕ) (x : Space p n) (f : Bits) :=
  ∀ w : List Bool, Bit (e+w.length) (L (fun t=>run w.reverse (x t) (i t))) (f w)
variable {i : Index n} {x y : Space p n} {f g : Bits} {L : Weight p ι}
lemma nilSee (L : Weight p ι) (i : Index n) (e : ℕ) : See L i e 0 0 := by
  intro w
  have z {k : ℕ} (w : List Bool) : run w (0:V p k)=0 := by
    induction w <;> simp_all only [run,step,solve,mulVec_zero]
  refine ⟨0,?_,map_zero _⟩
  simp only [Pi.zero_apply,z,mul_zero]
  exact map_zero L
lemma See.plus (ha : See L i e x f) (hb : See L i e y g) : See L i e (x+y) (f+g) := by
  intro w
  have h:=(ha w).plus (hb w)
  rw [←map_add] at h
  simpa only [Pi.add_apply,run_add] using! h
lemma See.minus (ha : See L i e x f) (hb : See L i e y g) : See L i e (x-y) (f+g) := by
  intro w
  have h:=(ha w).minus (hb w)
  rw [←map_sub] at h
  simpa only [Pi.sub_apply,run_sub] using! h
lemma See.dbl (ha : See L i e x f) : See L i (e+1) ((2:Z p) • x) f := by
  intro w
  have h:=(ha w).dbl
  change Bit _ ((2:Z p) • L _) _ at h
  rw [←map_smul] at h
  rw [show e+1+w.length=e+w.length+1 by omega]
  simpa only [Pi.smul_apply,run_scale] using! h
lemma See.down (ha : See L i (e+1) x f) : See L i e x 0 := by
  intro w
  have a:=ha w
  rw [show e+1+w.length=e+w.length+1 by omega] at a
  exact a.down
def letter (b : Bool) (x : Space p n) : Space p n := fun t=>step b (x t)
lemma See.letter (ha : See L i e x f) (b : Bool) :
    See L i (e+1) (DiatomicBatch.letter b x) (fun w=>f (w++[b])) := by
  intro w
  have a:=ha (w++[b])
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,run,
    List.length_append,List.length_singleton,show e+(w.length+1)=e+1+w.length by omega] at a
  exact a
end
end DiatomicBatch

namespace DiatomicBatch
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
variable {p n : ℕ}
def swap (x : V p (2*n)) : V p (2*n) :=
  fun i => Sum.elim (r x) (l x) ((DiatomicBlocks.perm n).symm i)
lemma swapL (x : V p (2*n)) : l (swap x)=r x := by funext i;simp [l,swap,ev]
lemma swapR (x : V p (2*n)) : r (swap x)=l x := by funext i;simp [r,swap,od]
lemma swapInj : Function.Injective (swap (n:=n) (p:=p)) := by
  intro x y h
  have a : l x=l y := by rw [←swapR,←swapR,h]
  have b : r x=r y := by rw [←swapL,←swapL,h]
  funext i
  obtain ⟨j,rfl|rfl⟩:=part i
  · exact congrFun a j
  · exact congrFun b j

lemma calcK (hn : Reg p n) (x : V p (2*n)) :
    solve (l (K p (2*n) *ᵥ x)) = (step false (l x)+step true (l x))+(r x+step true (r x)) ∧
    solve (r (K p (2*n) *ᵥ x)) = (l x+step true (l x))+((2:Z p) • r x-step false (r x)) := by
  obtain ⟨a,b,c,d,_⟩:=dec p n
  simp only [lMv,rMv,a,b,c,d,add_mulVec,sub_mulVec,smul_mulVec,step,Bool.toNat_false,Bool.toNat_true,
    solve,mulVec_add,mulVec_sub,mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ hn,one_mulVec,and_self]
lemma calcA (hn : Reg p n) (x : V p (2*n)) :
    solve (l (A p (2*n) 0 *ᵥ x)) = step false (l x)+(step false (r x)+step true (r x)) ∧
    solve (r (A p (2*n) 0 *ᵥ x)) = (step false (l x)+step true (l x))+step true (r x) ∧
    solve (l (A p (2*n) 1 *ᵥ x)) = (step false (l x)+step true (l x))+step true (r x) ∧
    solve (r (A p (2*n) 1 *ᵥ x)) = step true (l x)+((2:Z p) • r x-step false (r x)) := by
  obtain ⟨_,_,_,_,a,b,c,d,f,g,h,u⟩:=dec p n
  rw [show A p n 1 + A p n 2 = (2:Z p) • K p n - A p n 0 by rw [full];abel] at u
  simp only [lMv,rMv,a,b,c,d,f,g,h,u,add_mulVec,sub_mulVec,smul_mulVec,step,Bool.toNat_false,Bool.toNat_true,
    solve,mulVec_add,mulVec_sub,mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ hn,one_mulVec,and_self]

variable {ι : Type} [Finite ι] {N : ι → ℕ} {L : Weight p ι} {i : Index N} {e : ℕ}
    {x : Space p (twice N)} {f g : Bits}
def left (x : Space p (twice N)) : Space p N := fun t => l (x t)
def right (x : Space p (twice N)) : Space p N := fun t => r (x t)
def turn (x : Space p (twice N)) : Space p (twice N) := fun t=>swap (mix (x t))
def Both (L : Weight p ι) (i : Index N) (e : ℕ) (x : Space p (twice N)) (v : Bits × Bits) :=
  See L i e (left x) v.1 ∧ See L i e (right x) v.2
def km (x : Space p N) : Space p N := fun t=>K p (N t) *ᵥ x t
def sys (x : Space p N) : Space p N := fun t=>solve (x t)
lemma turnInj (hn : ∀ t, Reg p (N t)) : Function.Injective (turn (N:=N) (p:=p)) := by
  intro x y h
  funext t
  exact mixInj (hn t) (swapInj (congrFun h t))
lemma turnL (x : Space p (twice N)) : left (turn x)=sys (right x) := by
  funext t;simp only [left,turn,swapL,mixR,sys,right]
lemma turnR (x : Space p (twice N)) : right (turn x)=sys (left x) := by
  funext t;simp only [right,turn,swapR,mixL,sys,left]

lemma mirror (hn : ∀ t, Reg p (N t)) (h : Both L i e x (f,g)) :
    Both L i e (turn (km x)) (f,g) := by
  have a : sys (left (km x))=(letter false (left x)+letter true (left x))+
      (right x+letter true (right x)) := funext fun t=>(calcK (hn t) (x t)).1
  have b : sys (right (km x))=(left x+letter true (left x))+
      ((2:Z p) • right x-letter false (right x)) := funext fun t=>(calcK (hn t) (x t)).2
  rw [Both,turnL,turnR,a,b]
  have x0:=(h.1.letter false).down
  have x1:=(h.1.letter true).down
  have y0:=(h.2.letter false).down
  have y1:=(h.2.letter true).down
  simpa only [zero_add,add_zero] using And.intro
    ((h.1.plus x1).plus (h.2.dbl.down.minus y0)) ((x0.plus x1).plus (h.2.plus y1))

lemma reflect (hn : ∀ t, Reg p (N t)) (hn' : ∀ t, Reg p (2*N t))
    (hl : See L i e (sys (left x)) g) (hr : See L i e (sys (right x)) f) :
    Both L i e (sys x) (f,g) := by
  let P := {z : Space p (twice N) // Both L i e z (f,g)}
  let F : P → P := fun z => ⟨turn (km z.val),mirror hn z.property⟩
  have fi : Function.Injective F := by
    intro a b eq
    have u:=turnInj hn (congrArg Subtype.val eq)
    exact Subtype.ext (funext fun t=>(hn' t).kinj (congrFun u t))
  have t : Both L i e (turn x) (f,g) := by
    rw [Both,turnL,turnR]
    exact ⟨hr,hl⟩
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective fi (⟨turn x,t⟩ : P)
  have eq : km z.val=x := turnInj hn (congrArg Subtype.val hz)
  have a : sys x=z.val := by
    rw [←eq]
    exact funext fun t=>(hn' t).inv _
  rw [a]
  exact z.property

def ordinary (d : ℕ) (x : Space p N) : Space p N := fun t=>A p (N t) d *ᵥ x t
lemma forward (hn : ∀ t, Reg p (N t)) (hn' : ∀ t, Reg p (2*N t))
    {v : Bits × Bits} (h : Both L i e x v) (b : Bool) :
    Both L i (e+1) (letter b x) (BinaryMoment.act b v) := by
  have x0:=h.1.letter false
  have x1:=h.1.letter true
  have y0:=h.2.letter false
  have y1:=h.2.letter true
  have a : sys (left (ordinary 0 x)) = letter false (left x)+
      (letter false (right x)+letter true (right x)) := funext fun t=>(calcA (hn t) (x t)).1
  have c : sys (right (ordinary 0 x)) = (letter false (left x)+letter true (left x))+
      letter true (right x) := funext fun t=>(calcA (hn t) (x t)).2.1
  have d : sys (left (ordinary 1 x)) = (letter false (left x)+letter true (left x))+
      letter true (right x) := funext fun t=>(calcA (hn t) (x t)).2.2.1
  have u : sys (right (ordinary 1 x)) = letter true (left x)+
      ((2:Z p) • right x-letter false (right x)) := funext fun t=>(calcA (hn t) (x t)).2.2.2
  change Both L i (e+1) (sys (ordinary b.toNat x)) _
  cases b <;> simp only [BinaryMoment.act,Bool.toNat_false,Bool.toNat_true,
    Bool.false_eq_true,if_false,if_true] <;> apply reflect hn hn'
  · rw [a]
    simpa only [Pi.add_def,add_assoc] using x0.plus (y0.plus y1)
  · rw [c]
    exact (x0.plus x1).plus y1
  · rw [d]
    exact (x0.plus x1).plus y1
  · rw [u]
    simpa only [Pi.add_def,add_assoc] using x1.plus (h.2.dbl.minus y0)
end
end DiatomicBatch

namespace DiatomicBatch
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600
variable {p e : ℕ} {ι : Type} [Finite ι] {N : ι → ℕ} {i : Index N} {L : Weight p ι} {f : Bits}

def seed (p : ℕ) (i : Index N) : Space p N := fun t=>unitV p (i t)
def first (p : ℕ) (i : Index N) : Space p N := sys (seed p i)
def evenI (i : Index N) : Index (twice N) := fun t=>ev (i t)
def oddI (i : Index N) : Index (twice N) := fun t=>od (i t)
lemma doubleSeed (hn : ∀ t,Reg p (N t)) (hn' : ∀ t,Reg p (2*N t))
    (h : See L i e (first p i) f) :
    Both L i e (first p (evenI i)) (0,f) ∧ Both L i e (first p (oddI i)) (f,0) := by
  have a : left (seed p (evenI i))=seed p i ∧ right (seed p (evenI i))=0 := by
    constructor <;> funext t v <;> simp [left,right,seed,evenI,l,r,unitV,ev,od]
  have b : left (seed p (oddI i))=0 ∧ right (seed p (oddI i))=seed p i := by
    constructor <;> funext t v <;> simp [left,right,seed,oddI,l,r,unitV,ev,od]
  have z : sys (0:Space p N)=0 := by funext t;simp [sys,solve]
  constructor <;> apply reflect hn hn'
  · rw [a.1];exact h
  · rw [a.2,z];exact nilSee L i e
  · rw [b.1,z];exact nilSee L i e
  · rw [b.2];exact h
end
end DiatomicBatch

theorem stern_diatomic_moment_doubling {p e : ℕ} {ι : Type} [Finite ι]
    {N : ι → ℕ} (L : DiatomicBatch.Weight p ι) (i : DiatomicBatch.Index N)
    (hn : ∀ t,DiatomicState.Reg p (N t)) (hn' : ∀ t,DiatomicState.Reg p (2*N t))
    {f : BinaryMoment.Data} (h : DiatomicBatch.See L i e (DiatomicBatch.first p i) f) :
    DiatomicBatch.See L (DiatomicBatch.evenI i) e
      (DiatomicBatch.first p (DiatomicBatch.evenI i)) (BinaryMoment.step f) := by
  let x:=DiatomicBatch.first p (DiatomicBatch.evenI i)
  have a (w : List Bool) : DiatomicBatch.Both L i (e+w.length) (fun t=>DiatomicState.run w.reverse (x t))
      (w.foldr BinaryMoment.act (0,f)) := by
    induction w with
    | nil => exact (DiatomicBatch.doubleSeed hn hn' h).1
    | cons c w ih =>
      simp only [List.reverse_cons,DiatomicState.run_append,List.length_cons,← Nat.add_assoc,List.foldr_cons]
      exact DiatomicBatch.forward hn hn' ih c
  intro w
  exact (a w).1 []
