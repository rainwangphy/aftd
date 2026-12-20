import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSixLeafPellLoss
import AFTD.Kb.Tcs.BonsaiSideRatioPrecisionUnbounded
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CodeA

/-!
# bonsai_deweight_unbounded_loss

Topic: combinatorics   Node: 639796944fda

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69922. Uses the normalized forest recurrence of bonsai_six_leaf_pell_loss and the identity of bonsai_side_ratio_precision_unbounded.

For every natural n,k,l with 2 ≤ k, 15*k+1 ≤ l and n=68*k+16+l, there exist two binary relations A,B on Fin n satisfying is_bonsai_ancestor_order. Each has exactly 15 leaves, where a leaf of A is a vertex x such that for every y, A x y implies x=y, and likewise for B. For every natural i ≤ 15*k, bonsai_hook_row A (n−i) equals bonsai_hook_row B (n−i). For every natural i < 12*k+4, bonsai_forest_row A Finset.univ (n−i) equals bonsai_forest_row B Finset.univ (n−i). At i=12*k+4 those two forest rows on the full vertex sets are unequal.
-/

namespace BonsaiLiftLoss
open BonsaiPell
attribute [local instance] Forest.ft
open scoped Classical
noncomputable section
set_option maxHeartbeats 780000
set_option maxRecDepth 3800
variable {R : Type} [CommRing R] {k j l : ℕ}

structure Args (k : ℕ) (R : Type) [CommRing R] where
  t : R
  z : R
  x : R
  r : R
  zx : z*x=1
  rt : r*(1+t)=1
  nil : t^(15*k+1)=0

namespace Args
variable (a : Args k R)
def u := a.t*a.z*a.r
def h := 1-a.u
def p (v : R) := a.r-a.u*(1-a.x)*v
def d := a.u^k
def val (A : Forest) := a.r^sz A * E A a.t a.z
def weight (A : Forest) := a.r^sz A * W A a.t a.z
lemma unitR : IsUnit a.r := IsUnit.of_mul_eq_one (1+a.t) a.rt
lemma unitZ : IsUnit a.z := IsUnit.of_mul_eq_one a.x a.zx
lemma unitX : IsUnit a.x := IsUnit.of_mul_eq_one a.z (mul_comm _ _ |>.trans a.zx)
lemma ut : a.u*a.x=a.t*a.r := by
  unfold u
  linear_combination a.t*a.r * a.zx
lemma ur : 1-a.u*a.x=a.r := by rw [a.ut]; linear_combination -a.rt
lemma nilU : a.u^(15*k+1) = 0 := by simp only [u,mul_pow,a.nil,zero_mul]
lemma unitH : IsUnit a.h := IsNilpotent.isUnit_one_sub (show IsNilpotent a.u from ⟨_,a.nilU⟩)
lemma zero (hj : 15*k+1 ≤ j) : a.u^j=0 := zero_of a.nilU hj
lemma valPlus (A B : Forest) : a.val (plus A B) = a.val A * a.val B := by
  rw [val,val,val,E_add,sz_plus,pow_add]; ring
lemma valCap (A : Forest) :
    a.val (cap A) = a.val A + a.u*(1-a.x)*a.u^sz A := by
  rw [val,val,sz_cap,E_cap,pow_succ,show a.u*(1-a.x)=a.r*a.t*(a.z-1) by
    rw [mul_sub,mul_one,a.ut]; unfold u; ring]
  unfold u
  rw [mul_pow (a.t*a.z) a.r]
  linear_combination a.r^sz A * E A a.t a.z * a.rt
lemma weightPlus (A B : Forest) :
    a.weight (plus A B) = a.u^sz B * a.weight A + a.u^sz A * a.weight B := by
  rw [weight,weight,weight,W_add,sz_plus,pow_add]
  simp only [u,mul_pow]
  ring
lemma weightCap (A : Forest) (g : 15*k+1 ≤ sz A) :
    a.weight (cap A) = a.val A + a.u*a.x * a.weight A := by
  rw [weight,weight,val,W_cap _ _ _ (zero_of a.nil g),sz_cap,pow_succ,a.ut]
  linear_combination a.r^sz A * E A a.t a.z * a.rt
lemma padE (A : Forest) (g : 15*k+1 ≤ sz A) (j : ℕ) :
    a.val (pad j A) = a.val A := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pad,a.valCap,ih,padSize,a.zero (by omega),mul_zero,add_zero]
lemma padW (A : Forest) (g : 15*k+1 ≤ sz A) (j : ℕ) :
    a.r * a.weight (pad j A) - a.val A = (a.u*a.x)^j*(a.r*a.weight A-a.val A) := by
  induction j with
  | zero => simp [pad]
  | succ j ih =>
    rw [pad,a.weightCap _ (by rw [padSize]; omega),a.padE _ g,pow_succ',mul_assoc (a.u*a.x) ((a.u*a.x)^j),←ih]
    have f := a.ur
    linear_combination -a.val A * f
lemma stem (A : Forest) (g : 15*k+1 ≤ sz A) (b : 15*k+1 ≤ j) :
    a.r*a.weight (pad j A) = a.val A := by
  have t := a.padW A g j
  rw [mul_pow,a.zero b,zero_mul,zero_mul] at t
  exact sub_eq_zero.mp t

def path (j : ℕ) := pad j nilF
lemma pathSize (j : ℕ) : sz (path j)=j := by simp [path,padSize]
lemma pathLeaf (j : ℕ) (hj : 0<j) : tips (path j)=1 := by
  cases j with
  | zero => omega
  | succ j =>
    clear hj
    induction j with
    | zero => exact tipOne
    | succ j ih =>
      change tips (cap (path (j+1)))=1
      rw [tipCap _ (by rw [pathSize]; omega)]
      exact ih
lemma pathCode (j : ℕ) : a.h*a.val (path j) = a.p (a.u^j) := by
  induction j with
  | zero =>
    change a.h * a.val nilF = _
    rw [val,sz_nil,E_nil,pow_zero,one_mul,mul_one,pow_zero,p,h,←a.ur]
    ring
  | succ j ih =>
    change a.h*a.val (cap (path j)) = _
    rw [a.valCap,mul_add,ih,pathSize,p,p,h,pow_succ]
    ring

def P (k : ℕ) := plus (path (4*k)) (path (4*k+2))
def Q (k : ℕ) := plus (path (4*k+1)) (path (4*k+1))
def U (k : ℕ) := plus (plus (path (3*k)) (path (3*k))) (plus (path (3*k+1)) (path (3*k+1)))
def V (k : ℕ) := plus (plus (path (4*k)) (path (4*k))) (path (4*k+2))
def Z (k : ℕ) := plus (plus (path (4*k+1)) (path (4*k+1))) (path (4*k+1))
def A (k : ℕ) := plus (plus (plus (cap (U k)) (V k)) (cap (Z k))) (path (16*k+2))
def B (k : ℕ) := plus (plus (plus (U k) (cap (V k))) (Z k)) (path (16*k+3))
def roots (G S : Forest) (l : ℕ) := plus G (pad l S)
def left (k l : ℕ) := roots (Q k) (plus (A k) (P k)) l
def right (k l : ℕ) := roots (P k) (plus (B k) (Q k)) l

lemma sizes (k : ℕ) :
    sz (P k)=8*k+2 ∧ sz (Q k)=8*k+2 ∧
    sz (A k)=52*k+11 ∧ sz (B k)=52*k+11 := by
  simp only [P,Q,A,B,U,V,Z,sz_plus,sz_cap,pathSize]
  omega

lemma orders (k l : ℕ) :
    sz (cap (left k l))=68*k+16+l ∧ sz (cap (right k l))=68*k+16+l := by
  obtain ⟨p,q,u,v⟩ := sizes k
  simp only [left,right,roots,sz_cap,sz_plus,padSize,p,q,u,v]
  omega

lemma leaves15 (g : 2≤k) (l : ℕ) :
    tips (cap (left k l))=15 ∧ tips (cap (right k l))=15 := by
  obtain ⟨p,q,u,v⟩ := sizes k
  have e : tips (A k)=11 ∧ tips (B k)=11 := by
    have cu : 0<sz (U k) := by simp only [U,sz_plus,pathSize]; omega
    have cv : 0<sz (V k) := by simp only [V,sz_plus,pathSize]; omega
    have cz : 0<sz (Z k) := by simp only [Z,sz_plus,pathSize]; omega
    simp only [A,B,tipPlus,tipCap _ cu,tipCap _ cv,tipCap _ cz]
    simp only [U,V,Z,tipPlus,pathLeaf (3*k) (by omega),
      pathLeaf (3*k+1) (by omega),
      pathLeaf (4*k) (by omega),
      pathLeaf (4*k+1) (by omega),
      pathLeaf (4*k+2) (by omega),
      pathLeaf (16*k+2) (by omega),
      pathLeaf (16*k+3) (by omega)]
    decide
  have a1 : tips (P k)=2 := by rw [P,tipPlus,pathLeaf _ (by omega),pathLeaf _ (by omega)]
  have a2 : tips (Q k)=2 := by rw [Q,tipPlus,pathLeaf _ (by omega)]
  have c1 : 0 < sz (left k l) := by rw [left,roots,sz_plus,q]; omega
  have c2 : 0 < sz (right k l) := by rw [right,roots,sz_plus,p]; omega
  rw [tipCap _ c1,tipCap _ c2,left,right,roots,roots,tipPlus,tipPlus (P k),
    padTips _ _ (by rw [sz_plus,u]; omega),padTips _ _ (by rw [sz_plus,v]; omega),
    tipPlus,tipPlus,e.1,e.2,a1,a2]
  decide

def fU := (a.p (a.d^3))^2 * (a.p (a.d^3*a.u))^2
def fV := (a.p (a.d^4))^2 * a.p (a.d^4*a.u^2)
def fZ := (a.p (a.d^4*a.u))^3
def c := a.u*(1-a.x)*a.d^12*a.u^2
def fA := (a.fU+a.c*a.h^4)*a.fV*(a.fZ+a.c*a.u*a.h^3)*a.p (a.d^16*a.u^2)
def fB := a.fU*(a.fV+a.c*a.h^3)*a.fZ*a.p (a.d^16*a.u^3)
def fP := a.p (a.d^4)*a.p (a.d^4*a.u^2)
def fQ := (a.p (a.d^4*a.u))^2

lemma dp (j : ℕ) : a.u^(j*k)=a.d^j := by rw [Nat.mul_comm,pow_mul,d]
lemma ep (j b : ℕ) : a.u^(j*k+b)=a.d^j*a.u^b := by rw [pow_add,a.dp]
lemma codeU : a.h^4*a.val (U k) = a.fU := by
  rw [U,a.valPlus,a.valPlus,a.valPlus,fU,show a.d^3*a.u=a.u^(3*k+1) by rw [a.ep,pow_one],←a.dp,←a.pathCode,←a.pathCode]
  ring
lemma codeV : a.h^3*a.val (V k) = a.fV := by
  rw [V,a.valPlus,a.valPlus,fV,←a.ep,←a.dp,←a.pathCode,←a.pathCode]
  ring
lemma codeZ : a.h^3*a.val (Z k) = a.fZ := by
  rw [Z,a.valPlus,a.valPlus,fZ,show a.d^4*a.u=a.u^(4*k+1) by rw [a.ep,pow_one],←a.pathCode]
  ring
lemma codeP : a.h^2*a.val (P k) = a.fP := by
  rw [P,a.valPlus,fP,←a.ep,←a.dp,←a.pathCode,←a.pathCode]
  ring
lemma codeQ : a.h^2*a.val (Q k) = a.fQ := by
  rw [Q,a.valPlus,fQ,show a.d^4*a.u=a.u^(4*k+1) by rw [a.ep,pow_one],←a.pathCode]
  ring
lemma codeA : a.h^11*a.val (A k) = a.fA := by
  have eu : sz (U k) = 12*k+2 := by simp only [U,sz_plus,pathSize]; omega
  have ez : sz (Z k) = 12*k+3 := by simp only [Z,sz_plus,pathSize]; omega
  rw [A,a.valPlus,a.valPlus,a.valPlus,a.valCap,a.valCap,eu,ez,a.ep,a.ep,fA,
    ←a.codeU,←a.codeV,←a.codeZ,←a.ep 16 2,←a.pathCode,c]
  ring
lemma codeB : a.h^11*a.val (B k) = a.fB := by
  have ev : sz (V k) = 12*k+2 := by simp only [V,sz_plus,pathSize]; omega
  rw [B,a.valPlus,a.valPlus,a.valPlus,a.valCap,ev,a.ep,fB,
    ←a.codeU,←a.codeV,←a.codeZ,←a.ep 16 3,←a.pathCode,c]
  ring

def core := a.fA*a.fP-a.fB*a.fQ
def diff := (a.fA-a.fB)*a.fP*a.fQ
lemma proofCap :
    (∃ T, a.core = a.u^(4*k+1)*((a.x-1)*a.h^2*a.r^12+a.u^(3*k)*T)) ∧
    a.r*a.diff+(a.u*a.x)*(a.u^(8*k+2))*a.h^2*a.core=0 := by
  have h₁ := bonsai_side_ratio_precision_unbounded a.u a.x k
  have e : a.u^(8*k+2)=a.d^8*a.u^2 := a.ep _ _
  rw [e]
  unfold diff
  rw [←mul_assoc a.r,←mul_assoc a.r]
  unfold core fA fB fU fV fZ fP fQ p c
  rw [←a.ur]
  have j := h₁.2
  rw [a.nilU] at j
  exact ⟨h₁.1,zero_dvd_iff.mp j⟩

lemma through (G F : Forest) (v : sz G=8*k+2)
    (m : 15*k+1 ≤ sz F) (gl : 15*k+1 ≤ l) :
    a.val (cap (roots G F l)) = a.val G * a.val F ∧
    a.r*a.weight (cap (roots G F l)) =
      a.r * (a.val G * a.val F) + a.u*a.x*a.u^(8*k+2)*a.val F := by
  have b : 15*k+1 ≤ sz (roots G F l) := by rw [roots,sz_plus,padSize]; omega
  have z : 15*k+1 ≤ sz (pad l F) := by rw [padSize]; omega
  rw [a.valCap,a.zero b,mul_zero,add_zero,a.weightCap _ b,roots,
    a.valPlus,a.padE _ m,a.weightPlus,a.zero z,zero_mul,zero_add,v]
  refine ⟨rfl,?_⟩
  linear_combination a.u*a.x*a.u^(8*k+2) * a.stem F m gl

lemma applyA (gl : 15*k+1 ≤ l) :
    a.h^15*(a.val (cap (left k l))-a.val (cap (right k l))) = a.diff ∧
    a.h^15*(a.r*a.weight (cap (left k l))-a.r*a.weight (cap (right k l))) =
      a.r*a.diff+(a.u*a.x)*(a.u^(8*k+2))*a.h^2*a.core := by
  obtain ⟨p,q,u,v⟩ := sizes k
  obtain ⟨a1,a2⟩ := a.through (Q k) (plus (A k) (P k)) q (by rw [sz_plus,u]; omega) gl
  obtain ⟨b1,b2⟩ := a.through (P k) (plus (B k) (Q k)) p (by rw [sz_plus,v]; omega) gl
  rw [left,right,a1,a2,b1,b2,a.valPlus,a.valPlus,diff,core,←a.codeA,←a.codeB,←a.codeP,←a.codeQ]
  constructor <;> ring

lemma weightedTie (gl : 15*k+1 ≤ l) :
    W (cap (left k l)) a.t a.z = W (cap (right k l)) a.t a.z := by
  have h := (a.applyA gl).2.trans a.proofCap.2
  have e := sub_eq_zero.mp ((a.unitH.pow 15).mul_left_cancel (h.trans (mul_zero _).symm))
  obtain ⟨u,v⟩ := orders k l
  rw [weight,weight,u,v] at e
  exact (a.unitR.pow _).mul_left_cancel (a.unitR.mul_left_cancel e)

lemma apart (g : 2 ≤ k) (gl : 15*k+1 ≤ l) (nz : a.t^(12*k+4) ≠ 0)
    (uz : IsUnit (a.z-1)) :
    E (cap (left k l)) a.t a.z ≠ E (cap (right k l)) a.t a.z := by
  intro bad
  have e := (a.applyA gl).1
  obtain ⟨w,v⟩ := orders k l
  rw [val,val,w,v,bad,sub_self,mul_zero] at e
  obtain ⟨⟨T,h⟩,q⟩ := a.proofCap
  rw [←e,mul_zero,zero_add,h] at q
  have ux : IsUnit (a.x-1) := by
    rw [show a.x-1 = -(a.x*(a.z-1)) by linear_combination a.zx]
    exact (a.unitX.mul uz).neg
  have nil0 : IsNilpotent (a.u^(3*k)*T) := by
    refine ⟨15*k+1,?_⟩
    rw [mul_pow,←pow_mul,a.zero (Nat.le_mul_of_pos_left _ (by omega)),zero_mul]
  have u : IsUnit ((a.x-1)*a.h^2*a.r^12+a.u^(3*k)*T) :=
    nil0.isUnit_add_left_of_commute ((ux.mul (a.unitH.pow _)).mul (a.unitR.pow _)) (Commute.all _ _)
  have p : a.u^(12*k+4)=0 := by
    apply (a.unitX.mul ((a.unitH.pow 2).mul u)).mul_left_cancel
    rw [mul_zero]
    rw [show 12*k+4=1+(8*k+2)+(4*k+1) by omega,pow_add,pow_add,pow_one]
    convert q using 1
    ring
  rw [Args.u,mul_assoc,mul_pow] at p
  exact nz (((a.unitZ.mul a.unitR).pow (12*k+4)).mul_right_cancel (p.trans (zero_mul _).symm))

lemma plainTie (gl : 15*k+1 ≤ l) (hz : a.t^(12*k+4)=0) :
    E (cap (left k l)) a.t a.z = E (cap (right k l)) a.t a.z := by
  have z : a.u^(12*k+4) = 0 := by simp only [u,mul_pow,hz,zero_mul]
  obtain ⟨⟨T,h⟩,q⟩ := a.proofCap
  have d : a.diff = 0 := by
    rw [show 12*k+4=1+(8*k+2)+(4*k+1) by omega,pow_add,pow_add,pow_one] at z
    apply a.unitR.mul_left_cancel
    rw [mul_zero]
    rw [h] at q
    linear_combination q - a.x*a.h^2*((a.x-1)*a.h^2*a.r^12+a.u^(3*k)*T)*z
  have r := (a.applyA gl).1.trans d
  have e := sub_eq_zero.mp ((a.unitH.pow 15).mul_left_cancel (r.trans (mul_zero _).symm))
  obtain ⟨w,v⟩ := orders k l
  rw [val,val,w,v] at e
  exact (a.unitR.pow _).mul_left_cancel e

end Args

open Polynomial Finset
variable {n m : ℕ}
abbrev Z := Polynomial ℤ
abbrev Poly := Polynomial Z
abbrev K := FractionRing Z
local notation "ι" => algebraMap Z K

lemma quotient (m : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (f : Poly →+* R),
      (∀ p q, f p=f q ↔ ∀ j < m, p.coeff j=q.coeff j) ∧
      IsUnit (f (C X)) ∧ IsUnit (f (C X)-1) ∧
      (f X)^m=0 ∧ (∀ i < m, (f X)^i ≠ 0) := by
  let I : Ideal K[X] := Ideal.span {X^m}
  let S := K[X] ⧸ I
  let q := Ideal.Quotient.mk I
  let f : Poly →+* S := q.comp (Polynomial.mapRingHom ι)
  have inj := IsFractionRing.injective Z K
  have h (p r : Poly) : f p=f r ↔ ∀ j < m, p.coeff j=r.coeff j := by
    change q (p.map ι) = q (r.map ι) ↔ _
    rw [Ideal.Quotient.eq,←Polynomial.map_sub,Ideal.mem_span_singleton,X_pow_dvd_iff]
    simp only [coeff_map,coeff_sub,map_sub,sub_eq_zero,inj.eq_iff]
  have u (p : Z) (np : p ≠ 0) : IsUnit (f (C p)) := by
    have v : IsUnit (ι p) := isUnit_iff_ne_zero.mpr (fun e => np (inj (e.trans (map_zero _).symm)))
    change IsUnit (q ((C p).map ι))
    rw [map_C]
    exact (v.map C).map q
  refine ⟨S,inferInstance,f,h,u _ X_ne_zero,?_,?_,?_⟩
  · rw [←map_one f,←map_sub,←map_one (C:Z →+* Poly),←map_sub]
    exact u _ (by simpa using (X_sub_C_ne_zero (1:ℤ)))
  · rw [←map_pow,←map_zero f,h]
    intro i hi
    rw [coeff_X_pow,if_neg (by omega),coeff_zero]
  intro i hi e
  rw [←map_pow,←map_zero f,h] at e
  have w := e i hi
  simp at w

def plain (A : Fin n → Fin n → Prop) (t z : R) :=
  ∑ S : Finset (Fin n), mass A t z S

lemma readPlain (A : Fin n → Fin n → Prop) (b : m≤n) :
    (plain A (X:Poly) (C X)).coeff (n-m) = bonsai_forest_row A univ m := by
  have hs (s : Finset (Fin n)) :
      mass A (X:Poly) (C X) s = C (X^missed A s) * X^(n-s.card) := by
    rw [mass,Fintype.card_fin,map_pow,mul_comm]
  unfold plain bonsai_forest_row
  simp_rw [hs]
  rw [finsetSum_coeff]
  have he : (univ : Finset (Fin n)).powersetCard m =
      univ.filter (fun s : Finset (Fin n) => s.card=m) := by ext; simp
  rw [he,sum_filter]
  refine sum_congr rfl ?_
  intro s _
  have h := card_le_univ s
  rw [Fintype.card_fin] at h
  rw [coeff_C_mul_X_pow]
  have eqv : n-m=n-s.card ↔ s.card=m := by omega
  have he : misses A s = (univ : Finset (Fin n)).filter (fun x => ∀ y ∈ s, ¬A x y) := by
    ext x
    simp [misses,hits]
  simp only [eqv,missed,he]

lemma sendPlain (F : Forest) (e : Fin n ≃ F.V) (f : Poly →+* R) :
    f (plain (liftA F e) (X:Poly) (C X)) = E F (f X) (f (C X)) := by
  let g := e.finsetCongr
  rw [plain,map_sum,E]
  refine Fintype.sum_equiv g _ _ ?_
  intro s
  have h : missed (liftA F e) s = missed F.A (g s) := by
    unfold missed misses
    apply card_equiv e
    intro x
    simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]
    simp [g,liftA]
    constructor
    · intro q y hy
      simpa using q (e.symm y) hy
    · intro q y hy
      exact q (e y) (by simpa using hy)
  have hs : (g s).card = s.card := card_map _
  rw [mass,map_mul,map_pow,map_pow,mass,h,hs,Fintype.card_congr e]

lemma sendWeighted (F : Forest) (e : Fin n ≃ F.V) (f : Poly →+* R) :
    f (score (liftA F e) (X:Poly) (C X)) = W F (f X) (f (C X)) := by
  rw [lift_score]
  simp only [W,score,mass,map_sum,map_mul,map_pow,map_natCast]

lemma inputs (t z : R) (uz : IsUnit z) (h : t^(15*k+1)=0) :
    ∃ a : Args k R, a.t=t ∧ a.z=z := by
  obtain ⟨x,hx⟩ := uz.exists_right_inv
  obtain ⟨r,hr⟩ := (IsNilpotent.isUnit_one_add (show IsNilpotent t from ⟨_,h⟩)).exists_left_inv
  exact ⟨⟨t,z,x,r,hx,hr,h⟩,rfl,rfl⟩

lemma readHook (A : Fin n → Fin n → Prop) (b : m≤n) :
    (score A (X:Poly) (C X)).coeff m = bonsai_hook_row A (n-m) := by
  have e := extract A (n-m) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin,Nat.sub_sub_self b] at e
  rw [e,BonsaiPell.row_eq]

lemma readForest (A : Fin n → Fin n → Prop) (b : m≤n) :
    (plain A (X:Poly) (C X)).coeff m = bonsai_forest_row A univ (n-m) := by
  have e := readPlain A (m:=n-m) (by omega)
  rw [Nat.sub_sub_self b] at e
  exact e

lemma build {n k l : ℕ} (kg : 2 ≤ k)
    (gl : 15*k+1 ≤ l) (hn : n = 68*k+16+l) :
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=15 ∧ {x | ∀ y, B x y → x=y}.ncard=15 ∧
      (∀ i ≤ 15*k, bonsai_hook_row A (n-i) = bonsai_hook_row B (n-i)) ∧
      (∀ i < 12*k+4, bonsai_forest_row A Finset.univ (n-i) =
        bonsai_forest_row B Finset.univ (n-i)) ∧
      bonsai_forest_row A Finset.univ (n-(12*k+4)) ≠
        bonsai_forest_row B Finset.univ (n-(12*k+4)) := by
  let T := cap (Args.left k l)
  let S := cap (Args.right k l)
  have ht : sz T=n := (Args.orders k l).1.trans hn.symm
  have hs : sz S=n := (Args.orders k l).2.trans hn.symm
  let e : Fin n ≃ T.V := (Fintype.equivFinOfCardEq ht).symm
  let f : Fin n ≃ S.V := (Fintype.equivFinOfCardEq hs).symm
  let A := liftA T e
  let B := liftA S f
  refine ⟨A,B,lift_order (Args.left k l) e,lift_order (Args.right k l) f,
    (tipLift _ e).trans (Args.leaves15 kg l).1,(tipLift _ f).trans (Args.leaves15 kg l).2,?_,?_⟩
  · obtain ⟨R,inst,g,d,uz,_,hm,_⟩ := quotient (15*k+1)
    obtain ⟨a,at',az⟩ := inputs _ _ uz hm
    have v : g (score A (X:Poly) (C X)) = g (score B (X:Poly) (C X)) := by
      unfold A B
      rw [sendWeighted,sendWeighted,←at',←az]
      exact a.weightedTie gl
    intro i hi
    have w := (d _ _).mp v i (by omega)
    rw [readHook _ (by omega),readHook _ (by omega)] at w
    exact w
  have u : ∀ i < 12*k+4, bonsai_forest_row A univ (n-i) = bonsai_forest_row B univ (n-i) := by
    obtain ⟨R,inst,g,d,uz,_,hm,_⟩ := quotient (12*k+4)
    obtain ⟨a,at',az⟩ := inputs (k:=k) _ _ uz (zero_of hm (by omega))
    have v : g (plain A (X:Poly) (C X)) = g (plain B (X:Poly) (C X)) := by
      unfold A B
      rw [sendPlain,sendPlain,←at',←az]
      exact a.plainTie gl (by rw [at',hm])
    intro i hi
    have w := (d _ _).mp v i hi
    rw [readForest _ (by omega),readForest _ (by omega)] at w
    exact w
  refine ⟨u,?_⟩
  intro bad
  obtain ⟨R,inst,g,d,uz,uz1,hm,hnz⟩ := quotient (12*k+5)
  obtain ⟨a,at',az⟩ := inputs (k:=k) _ _ uz (zero_of hm (by omega))
  have v : g (plain A (X:Poly) (C X)) = g (plain B (X:Poly) (C X)) := by
    apply (d _ _).mpr
    intro i hi
    rw [readForest _ (by omega),readForest _ (by omega)]
    rcases lt_or_eq_of_le (show i ≤ 12*k+4 by omega) with h|rfl
    · exact u i h
    exact bad
  unfold A B at v
  rw [sendPlain,sendPlain,←at',←az] at v
  exact a.apart kg gl (by rw [at']; exact hnz _ (by omega)) (by rwa [az]) v
end
end BonsaiLiftLoss

theorem bonsai_deweight_unbounded_loss {n k l : ℕ} (kg : 2 ≤ k)
    (gl : 15*k+1 ≤ l) (hn : n = 68*k+16+l) :
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=15 ∧ {x | ∀ y, B x y → x=y}.ncard=15 ∧
      (∀ i ≤ 15*k, bonsai_hook_row A (n-i) = bonsai_hook_row B (n-i)) ∧
      (∀ i < 12*k+4, bonsai_forest_row A Finset.univ (n-i) =
        bonsai_forest_row B Finset.univ (n-i)) ∧
      bonsai_forest_row A Finset.univ (n-(12*k+4)) ≠
        bonsai_forest_row B Finset.univ (n-(12*k+4)) := by
  exact BonsaiLiftLoss.build kg gl hn
