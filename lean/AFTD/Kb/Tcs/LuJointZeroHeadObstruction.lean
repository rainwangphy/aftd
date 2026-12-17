import AFTD.Prelude
import AFTD.Kb.Tcs.LuJointZeroHeadLimit
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_joint_zero_head_obstruction

Topic: graphs   Node: 7061066552e5

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Experiments 64986, 64987, 64989. Testing whether variable moduli can cover all pairs of raw windows strictly below half the degree.

Over F5 at K=−1 and (m,r)=(13,6) or (15,7), a monic modulus Q of degree m and a root U cannot have simultaneous zero coefficients in degrees m−r through m−1. This includes n=31 prime and failure one slot below the half-degree obstruction.
-/

set_option maxHeartbeats 4200000
set_option maxRecDepth 5000
namespace LUSmallNorm
open Polynomial Finset
local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev Vec := List ℕ

def plus : Vec → Vec → Vec
  | [], b => b
  | a, [] => a
  | a::f,b::g => ((a+b)%5)::plus f g
def times (a : ℕ) (g : Vec) := g.map fun b => a*b%5
def mul : Vec → Vec → Vec
  | [],_ => []
  | a::f,g => plus (times a g) (0::mul f g)
def fifth : Vec → Vec
  | [] => []
  | a::f => a::0::0::0::0::fifth f
def clean : Vec → Vec
  | [] => []
  | a::f => let t := clean f; if a==0 && t.isEmpty then [] else a::t

abbrev Row := Vec × Vec × Vec × Vec
def check (p g : Vec) : Vec → Vec → List Row → Bool
  | _,b,[] => b==g
  | a,b,(r,u,t,v)::l =>
    clean (fifth a) == clean (plus r (mul p u)) &&
    clean (mul b (plus r [0,4])) == clean (plus t (mul p v)) &&
    check p g r t l

noncomputable section
def pol : Vec → F[X]
  | [] => 0
  | a::f => C (a:F) + X*pol f

lemma plus_ok (a b : Vec) : pol (plus a b)=pol a+pol b := by
  induction a generalizing b with
  | nil => simp [pol,plus]
  | cons x a ih =>
    cases b with
    | nil => simp [pol,plus]
    | cons y b =>
      simp only [plus,pol,ZMod.natCast_mod,Nat.cast_add,map_add,ih]
      ring

lemma times_ok (a : ℕ) (b : Vec) : pol (times a b) = C (a:F)*pol b := by
  induction b with
  | nil => simp [times,pol]
  | cons x b ih =>
    unfold times at *
    simp only [List.map_cons,pol,ZMod.natCast_mod,Nat.cast_mul,map_mul,ih]
    ring

lemma mul_ok (a b : Vec) : pol (mul a b)=pol a*pol b := by
  induction a with
  | nil => simp [mul,pol]
  | cons x a ih =>
    rw [mul,plus_ok,times_ok,pol,ih,pol,Nat.cast_zero,map_zero]
    ring

lemma fifth_ok (a : Vec) : pol (fifth a)=(pol a)^5 := by
  induction a with
  | nil => simp [fifth,pol]
  | cons x a ih =>
    have h : ((x:F)^5)=(x:F) := ZMod.pow_card _
    simp only [fifth,pol,Nat.cast_zero,map_zero,ih,add_pow_char _ _ 5,mul_pow,←map_pow,h]
    ring

lemma clean_ok (a : Vec) : pol (clean a)=pol a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [clean]
    split
    · rename_i h
      simp at h
      obtain ⟨rfl,z⟩ := h
      rw [z] at ih
      simp [pol,←ih]
    rw [pol,ih,pol]

lemma low (a : Vec) : (pol a).degree<↑a.length := by
  induction a with
  | nil => simp [pol]
  | cons x a ih =>
    rw [pol,List.length_cons]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
    rw [degree_mul,degree_X,Nat.cast_add,Nat.cast_one,add_comm]
    exact WithBot.add_lt_add_right (by simp) ih

def sw (x : F[X]) (n : ℕ) := ∏ i ∈ range n, (x^(5^(i+1))-X)

lemma all_dvd {A : F[X]} (hn : A≠0) : A ∣ sw X A.natDegree := by
  induction A using WellFounded.induction (measure (natDegree (R:=F))).wf with
  | h A ih =>
  by_cases unit : IsUnit A
  · exact unit.dvd
  obtain ⟨p,pm,pi,B,d⟩ := exists_monic_irreducible_factor A unit
  rw [mul_comm] at d
  have bn : B≠0 := by intro z;apply hn;rw [d,z,zero_mul]
  have deg : A.natDegree=B.natDegree+p.natDegree := by rw [d,natDegree_mul bn pm.ne_zero]
  have pos := pi.natDegree_pos
  have prev := ih B (show B.natDegree<A.natDegree by omega) bn
  rw [sw,deg,prod_range_add]
  rw [d]
  apply mul_dvd_mul prev
  let i := p.natDegree-1-(B.natDegree%p.natDegree)
  have l := Nat.mod_lt B.natDegree pos
  have v : B.natDegree+i+1=p.natDegree*(B.natDegree/p.natDegree+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div B.natDegree p.natDegree
    unfold i;omega
  apply dvd_trans _ (dvd_prod_of_mem _ (mem_range.mpr (show i<p.natDegree by unfold i; omega)))
  have nc : Nat.card F=5 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have q := pi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show p.natDegree ∣ B.natDegree+i+1 from ⟨_,v⟩)
  rw [nc] at q
  exact q

lemma chain {p g a b b₀ : Vec} {l : List Row} {A : F[X]} (i : ℕ)
    (dp : A ∣ pol p) (e : check p g a b l = true)
    (da : AdjoinRoot.mk A (pol a) = AdjoinRoot.mk A (X^(5^i)))
    (db : AdjoinRoot.mk A (pol b) = AdjoinRoot.mk A (sw X i)*AdjoinRoot.mk A (pol b₀)) :
    AdjoinRoot.mk A (pol g)=AdjoinRoot.mk A (sw X (i+l.length))*AdjoinRoot.mk A (pol b₀) := by
  induction l generalizing i a b with
  | nil =>
    simp only [check,beq_iff_eq] at e
    subst b
    exact db
  | cons z l ih =>
    obtain ⟨r,u,t,v⟩ := z
    simp only [check,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨e₁,e₂⟩,ok⟩ := e
    have e₁ := congrArg pol e₁
    have e₂ := congrArg pol e₂
    have m := (AdjoinRoot.mk_eq_zero (f:=A)).mpr dp
    rw [clean_ok,clean_ok,fifth_ok,plus_ok,mul_ok] at e₁
    rw [clean_ok,clean_ok,mul_ok,plus_ok,plus_ok,mul_ok] at e₂
    have h₁ := congrArg (AdjoinRoot.mk A) e₁
    have h₂ := congrArg (AdjoinRoot.mk A) e₂
    have x : pol [0,4] = -X := by
      have four : (4:F)= -1 := by decide
      simp [pol,four]
    have nr : AdjoinRoot.mk A (pol r)=AdjoinRoot.mk A (X^(5^(i+1))) := by
      rw [map_pow,da,map_add,map_mul,m,zero_mul,add_zero,←map_pow,←pow_mul,←pow_succ] at h₁
      exact h₁.symm
    have nt : AdjoinRoot.mk A (pol t)=
        AdjoinRoot.mk A (sw X (i+1))*AdjoinRoot.mk A (pol b₀) := by
      simp only [x,←sub_eq_add_neg,map_mul,map_sub,db,nr,map_add,m,zero_mul,add_zero] at h₂
      have inc : sw X (i+1)=sw X i*(X^(5^(i+1))-X) := prod_range_succ ..
      rw [←h₂,inc,map_mul,map_sub]
      ring
    rw [List.length_cons,show i+(l.length+1)=(i+1)+l.length by omega]
    exact ih (i+1) ok nr nt

lemma certificate {p g b : Vec} {l : List Row} {A : F[X]} {h : ℕ}
    (nz : A≠0) (deg : A.natDegree=h) (dp : A ∣ pol p)
    (ck : check p g [0,1] b l) (sz : l.length=h)
    (lt : g.length ≤ h) (ng : pol g ≠ 0) : False := by
  have c := chain (b₀:=b) (A:=A) 0 dp ck (by simp [pol]) (by simp [pol,sw])
  rw [zero_add,sz,←deg,(AdjoinRoot.mk_eq_zero (f:=A)).mpr (all_dvd nz),
    zero_mul] at c
  have big := degree_le_of_dvd ((AdjoinRoot.mk_eq_zero (f:=A)).mp c) ng
  rw [degree_eq_natDegree nz,deg] at big
  exact (not_lt_of_ge big) ((low g).trans_le (by exact_mod_cast lt))

lemma half {U V : F[X]} {c : F} {h : ℕ} (hc : c≠0) (hh : 1≤h)
    (u : LUCurve.Low U h) (v : LUCurve.Low V h)
    (eq : (X*U+C c)*(X*V+C c)=X^(2*h)*C c+(C c)^2+X*C (-1)) :
    ∃ A : F[X], A≠0 ∧ A.natDegree=h ∧ A ∣ X^(2*h)+C c-X*C c⁻¹ := by
  let A := X*U+C c
  let B := X*V+C c
  have n (T : F[X]) : X*T+C c≠0 := by
    intro e
    have t := congrArg (eval (0:F)) e
    simp [hc] at t
  have l (T : F[X]) (z : LUCurve.Low T h) : (X*T+C c).natDegree ≤ h := by
    by_cases w : T=0
    · simp [w]
    apply (natDegree_add_le _ _).trans
    rw [natDegree_mul X_ne_zero w,natDegree_X,natDegree_C]
    have := z.deg w
    omega
  have lc : C c≠0 := C_ne_zero.mpr hc
  have d : ((C c)^2+X*C (-1)).natDegree ≤ 1 := by
    rw [←map_pow]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    apply natDegree_mul_le.trans
    simp
  have s := congrArg natDegree eq
  rw [natDegree_mul (n U) (n V),add_assoc,natDegree_add_eq_left_of_natDegree_lt (p:=X^(2*h)*C c) (q:=(C c)^2+X*C (-1))
    (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) lc,natDegree_X_pow,natDegree_C];omega),
    natDegree_mul (pow_ne_zero _ X_ne_zero) lc,natDegree_X_pow,natDegree_C] at s
  refine ⟨A,n U,?_,B*C c⁻¹,?_⟩
  · unfold A
    have := l V v
    have := l U u
    omega
  unfold A B
  rw [←mul_assoc,eq,map_neg,map_one,add_mul,add_mul,mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,
    mul_one,pow_two,mul_assoc (C c),←map_mul,mul_inv_cancel₀ hc,map_one]
  ring

def t71 : List Row := [
  ([0,0,0,0,0,1],[],[0,0,0,0,1,3,1,1,3,4,4,4,1,3],[]),
  ([0,0,0,0,0,0,0,0,0,0,0,4,1],[0,0,0,0,0,0,0,0,0,0,0,1],[3,3,1,1,2,1,1,3,4,4,1,1,4,4],[2,4,3,2,0,3,4,0,0,3,3,3]),
  ([3,4,4,4,1,1,1,1,1,0,0,0,0,1],[2,3,4,0,4,3,2,1,0,0,0,0,0,4,2,4,0,0,1,3,1,0,0,0,0,0,0,1,4,0,0,0,4,1,0,0,0,0,0,0,0,4,0,0,0,0,1],[1,0,4,0,3,4,4,0,3,1,4,3,1,2],[3,1,1,1,1,0,1,3,4,1,1,4,4]),
  ([2,2,0,3,1,4,4,2,3,2,0,0,3,4],[1,4,4,1,0,0,1,4,1,4,3,3,0,1,0,0,1,0,0,0,0,1,0,1,3,1,1,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,1],[4,3,4,3,1,4,1,0,3,3,3,0,4,3],[3,1,0,4,0,3,2,3,0,0,0,0,3]),
  ([4,0,2,0,3,4,4,1,4,1,4,0,1,3],[3,3,1,1,3,1,2,1,2,1,2,2,1,3,0,0,4,3,0,4,3,2,0,4,2,4,3,0,0,0,0,2,2,3,0,0,0,1,4,0,0,0,0,0,0,0,3,0,0,0,0,4],[3,1,3,2,3,0,2,4,1,2,3,1,2,3],[3,0,3,0,3,4,4,3,1,1,4,0,4]),
  ([0,4,4,1,3,3,4,0,0,1,3,3,1],[4,0,1,0,2,4,0,0,0,4,3,0,4,4,0,0,4,4,2,3,1,1,1,2,4,3,4,0,0,0,0,1,4,1,0,0,4,2,3,0,0,0,0,0,0,0,1,0,0,0,0,3],[0,2,0,0,0,0,4,4,3,0,2,4,0,2],[0,2,2,3,1,3,2,1,0,1,1,3]),
  ([1,2,3,4,3,2,4,4,3,4,0,0,3,2],[4,2,4,0,2,4,0,1,3,4,3,3,0,3,4,3,4,4,2,3,1,0,2,3,0,0,0,2,3,0,0,1,4,1,0,0,3,0,0,0,0,3,0,0,0,0,1],[2,3,0,3,2,1],[3,2,4,2,3,3,1,2,4,1,3,1,4])]

lemma t71_ok : check [1,4,0,0,0,0,0,0,0,0,0,0,0,0,1] [2,3,0,3,2,1] [0,1] [0,0,0,4,2,4,4,1,3] t71 := by decide +kernel

lemma t71_no {A : F[X]} (nz : A≠0) (d : A.natDegree=7)
    (bad : A ∣ X^(2*7)+C (1:F)-X*C ((1:F)⁻¹)) : False := by
  apply certificate nz d _ t71_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((2:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (1:F)⁻¹=(1:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (4:F) = -(1:F) := by decide +kernel
  rw [z,map_neg]
  try rw [map_one]
  ring

def t72 : List Row := [
  ([0,0,0,0,0,1],[],[0,1,2,0,4,4,0,3,3,1,3,2,3,4],[]),
  ([0,0,0,0,0,0,0,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,0,0,1],[1,2,2,1,3,2,1,2,3,2,2,1,2,1],[2,2,4,2,4,3,2,2,0,0,1,2]),
  ([4,3,2,3,3,2,3,2,3,0,0,0,0,1],[3,3,1,0,1,3,3,1,0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,0,0,0,0,4,4,0,0,0,4,4,0,0,0,0,0,0,0,3,0,0,0,0,3],[0,1,2,2,0,2,3,1,2,3,2,3,3,1],[2,0,1,3,3,1,0,1,2,2,1,2,1]),
  ([0,0,1,4,2,3,4,2,1,4,1,2,2],[2,3,4,4,0,0,3,1,1,2,1,3,1,4,0,0,3,0,0,0,0,2,0,4,3,4,3,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,1],[3,3,2,4,1,2,0,3,0,3,3,4,2],[1,0,1,4,0,0,4,1,2,3,3,2]),
  ([3,1,1,2,2,2,1,2,0,4,2,1,3,2],[1,1,1,3,1,3,4,0,0,3,4,3,3,1,1,3,4,2,0,1,3,2,3,3,0,0,1,1,1,0,0,4,1,1,0,0,1,0,0,0,0,2,0,0,0,0,2],[1,2,3,3,3,1,3,1,0,2,3,1,4,3],[4,2,1,3,4,1,1,3,3,0,4,4]),
  ([1,2,4,2,1,2,2,1,3,2,1,2,4,4],[1,3,0,4,3,4,0,2,4,0,0,4,4,4,3,4,1,2,4,4,2,2,1,4,1,3,0,3,3,0,0,4,4,4,0,0,2,1,1,0,0,1,0,0,0,0,3,0,0,0,0,2],[3,3,0,4,1,0,1,3,2,3,4,0,1],[4,1,1,0,1,2,3,2,2,2,1,3,2]),
  ([3,4,2,2,4,0,1,3,4,4,1,2,4,2],[4,4,0,4,4,2,0,1,2,1,3,1,2,2,1,3,2,1,2,2,1,1,3,4,2,1,3,1,1,0,0,2,2,2,0,0,1,2,2,0,0,2,0,0,0,0,4,0,0,0,0,4],[3,2,0,1,3,1],[3,0,0,4,1,0,3,3,3,0,4,2])]

lemma t72_ok : check [2,2,0,0,0,0,0,0,0,0,0,0,0,0,1] [3,2,0,1,3,1] [0,1] [4,3,0,1,0,3,2,3,4] t72 := by decide +kernel

lemma t72_no {A : F[X]} (nz : A≠0) (d : A.natDegree=7)
    (bad : A ∣ X^(2*7)+C (2:F)-X*C ((2:F)⁻¹)) : False := by
  apply certificate nz d _ t72_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((3:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (2:F)⁻¹=(3:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (2:F) = -(3:F) := by decide +kernel
  rw [z,map_neg]
  try rw [map_one]
  ring

def t73 : List Row := [
  ([0,0,0,0,0,1],[],[4,3,2,2,1,1,3,3,0,3,2,3,4,1],[2,2]),
  ([0,0,0,0,0,0,0,0,0,0,0,2,2],[0,0,0,0,0,0,0,0,0,0,0,1],[4,2,2,2,3,0,3,4,2,3,0,0,0,1],[2,1,4,3,2,1,1,0,0,4,0,2]),
  ([1,2,3,2,2,3,2,3,2,0,0,0,0,1],[3,3,1,0,1,3,3,1,0,0,0,0,0,3,1,3,0,0,3,1,3,0,0,0,0,0,0,4,4,0,0,0,4,4,0,0,0,0,0,0,0,2,0,0,0,0,2],[2,4,0,4,1,0,3,1,4,2,4,3,1,1],[4,0,2,1,3,0,2,4,3,0,0,0,1]),
  ([2,0,2,1,3,2,4,1,4,3,2,2,3,2],[3,2,4,4,0,0,2,1,1,3,4,2,2,4,0,0,2,0,0,0,0,3,0,4,3,4,2,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,1],[3,3,1,3,0,3,3,0,0,1,2,0,4,3],[2,4,4,1,0,0,0,0,2,1,1,0,2]),
  ([0,1,1,3,1,4,3,2,2,4,3,2,3],[4,4,4,0,3,4,0,1,0,2,1,0,4,1,1,3,4,1,3,4,2,1,4,2,1,3,4,4,4,0,0,3,1,1,0,0,2,4,4,0,0,2,0,0,0,0,3,0,0,0,0,2],[4,1,2,4,0,4,1,2,2,0,4,1,3,4],[2,1,1,0,1,3,2,4,0,2,3,4]),
  ([2,4,1,3,1,4,2,2,3,0,3,2,1,2],[1,1,2,2,1,3,3,3,1,4,2,4,4,2,1,3,3,3,0,4,2,2,1,1,0,0,2,4,4,0,0,4,1,1,0,0,3,0,0,0,0,2,0,0,0,0,3],[3,4,0,2,2,0,0,2,1,4,4,3,1,2],[0,0,2,3,0,0,0,2,0,2,3,0,3]),
  ([2,2,2,3,4,3,3,4,1,2,1,4,3,2],[0,1,0,4,3,4,0,2,1,0,0,2,2,4,1,3,2,0,4,3,4,2,1,4,1,3,3,4,4,0,0,0,2,2,0,0,3,4,4,0,0,2,0,0,0,0,1,0,0,0,0,2],[1,2,0,1],[0,3,2,3,2,0,2,2,2,3,2,3,4])]

lemma t73_ok : check [3,3,0,0,0,0,0,0,0,0,0,0,0,0,1] [1,2,0,1] [0,1] [0,2,3,4,4,4,0,4,1,2,2] t73 := by decide +kernel

lemma t73_no {A : F[X]} (nz : A≠0) (d : A.natDegree=7)
    (bad : A ∣ X^(2*7)+C (3:F)-X*C ((3:F)⁻¹)) : False := by
  apply certificate nz d _ t73_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((1:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (3:F)⁻¹=(2:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (3:F) = -(2:F) := by decide +kernel
  rw [z,map_neg]
  try rw [map_one]
  ring

def t74 : List Row := [
  ([0,0,0,0,0,1],[],[3,1,0,3,1,4,0,2,3,1,4,3,2,2],[3,4,1,3]),
  ([0,0,0,0,0,0,0,0,0,0,0,1,4],[0,0,0,0,0,0,0,0,0,0,0,1],[1,4,4,3,3,3,3,0,4,2,0,2,2,2],[1,3,3,1,2,1,3,3,4,4,0,3]),
  ([2,1,1,1,4,4,4,4,4,0,0,0,0,1],[2,3,4,0,4,3,2,1,0,0,0,0,0,1,3,1,0,0,4,2,4,0,0,0,0,0,0,1,4,0,0,0,4,1,0,0,0,0,0,0,0,1,0,0,0,0,4],[1,4,4,1,0,3,2,0,4,3,0,3,3,3],[4,0,0,0,2,2,1,2,2,0,2,2,2]),
  ([1,2,3,2,4,1,4,0,2,0,2,0,1,3],[4,1,4,1,0,0,4,4,1,1,2,2,3,1,0,0,4,0,0,0,0,4,0,1,3,1,4,0,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,1],[3,1,4,4,3,2,1,2,3,4,4,4,2,2],[2,3,1,1,4,0,0,2,0,4,2,2,4]),
  ([3,0,2,2,0,3,0,2,3,2,2,2,4,4],[2,2,4,1,1,2,2,4,2,4,3,0,4,3,0,0,4,0,1,3,1,0,2,1,4,3,2,0,0,0,0,0,1,4,0,0,2,3,2,0,0,0,0,0,0,0,1,0,0,0,0,3],[1,4,2,3,3,2,2,3,0,3,0,2,4,2],[2,1,1,3,1,0,4,4,3,0,3,1,3]),
  ([0,1,0,4,3,0,2,1,2,0,2,0,4],[2,3,3,2,0,0,2,3,0,0,0,0,4,4,1,2,0,2,2,2,4,2,2,2,2,4,3,2,3,0,0,2,4,1,0,0,2,4,1,0,0,2,0,0,0,0,4,0,0,0,0,4],[4,1,4,0,2,2,0,0,0,4,2,2,4,3],[4,0,4,0,3,0,0,0,3,2,1,3]),
  ([2,2,3,1,1,0,2,2,4,0,1,3,2,1],[2,4,2,3,4,3,0,2,1,1,2,0,2,3,0,0,2,0,4,2,4,1,2,3,0,0,2,0,0,0,0,0,4,1,0,0,2,0,0,0,0,0,0,0,0,0,4],[3,1],[0,0,4,3,2,1,1,3,3,1,4,0,3])]

lemma t74_ok : check [4,1,0,0,0,0,0,0,0,0,0,0,0,0,1] [3,1] [0,1] [0,2,4,1,1,2,2,3,0,3,4,1,3] t74 := by decide +kernel

lemma t74_no {A : F[X]} (nz : A≠0) (d : A.natDegree=7)
    (bad : A ∣ X^(2*7)+C (4:F)-X*C ((4:F)⁻¹)) : False := by
  apply certificate nz d _ t74_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((3:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (4:F)⁻¹=(4:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (1:F) = -(4:F) := by decide +kernel
  have n : (4:F)= -1 := by decide
  rw [n,map_neg,map_one]
  try rw [map_one]
  ring

def t81 : List Row := [
  ([0,0,0,0,0,1],[],[4,2,2,3,0,1,4,4,2,4,0,2,2,4,2,2],[1,0,1]),
  ([0,0,0,0,0,0,0,0,0,4,1],[0,0,0,0,0,0,0,0,0,1],[2,2,2,2,3,3,1,2,3,2,0,0,2,1],[3,2,3,4,3,0,3,2,0,2]),
  ([0,0,4,3,2,1,0,0,0,0,0,0,0,4,2,4],[0,0,1,3,1,0,0,0,0,0,0,0,0,1,4,0,0,0,4,1,0,0,0,0,0,0,0,0,0,4,0,0,0,0,1],[3,2,2,2,1,4,4,2,2,2,1,0,0,2,1],[2,3,2,2,2,0,2,1,3,3,3,0,4]),
  ([0,4,4,4,2,1,2,2,2,1,2,4,4,4,4,2],[0,1,2,3,1,0,3,1,4,3,0,1,2,3,4,0,0,4,2,4,0,0,2,1,2,0,0,4,2,4,0,0,0,1,4,0,0,0,3,2,0,0,0,1,4,0,0,0,0,4,0,0,0,0,2,0,0,0,0,4],[3,3,1,1,2,0,0,0,4,3,4,4,1,4],[2,3,0,0,1,2,3,1,3,4,2,2,3,2]),
  ([0,4,2,2,2,4,4,0,3,2,0,2,3,0,1,3],[0,1,4,2,0,0,1,1,3,1,0,3,0,0,4,0,0,4,0,3,0,0,4,3,0,0,0,2,2,2,0,0,0,1,1,0,0,0,1,3,0,0,0,3,1,0,0,0,0,4,0,0,0,0,4,0,0,0,0,2],[0,0,1,3,3,1,1,0,1,0,4,3,2,3,1],[0,4,3,0,4,1,2,4,4,3,3,2,2]),
  ([0,0,0,0,3,1,1,4,0,0,2,3,0,4,1,4],[0,0,0,0,2,0,4,0,0,0,0,2,2,3,2,0,0,0,0,0,0,0,1,1,1,0,0,3,1,3,0,0,0,0,0,0,0,0,4,3,0,0,0,2,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,3],[4,4,1,3,3,3,3,1,3,4,3,1,4,1,4,1],[1,2,1,2,1,0,4,2,2,0,1,0,3,4]),
  ([0,4,2,4,2,3,1,3,0,1,0,4,4,4,3],[0,1,4,0,3,0,4,1,1,0,0,1,2,3,0,0,0,4,0,0,0,0,1,0,4,0,0,4,2,4,0,0,0,1,1,0,0,0,4,4,0,0,0,1,4,0,0,0,0,4,0,0,0,0,1,0,0,0,0,4],[4,3,2,3,0,1,0,4,3,3,1,2,3,0,4,2],[1,0,3,2,2,0,0,3,4,4,1,3,1,3]),
  ([0,4,4,2,1,3,3,4,0,3,2,0,1,3],[0,1,2,0,4,0,2,3,3,0,0,0,4,1,1,0,0,4,2,2,0,0,3,0,2,0,0,0,1,0,0,0,0,1,4,0,0,0,2,2,0,0,0,0,4,0,0,0,0,4,0,0,0,0,3],[3,1],[2,3,3,4,1,2,4,2,3,3,4,4,1])]

lemma t81_ok : check [1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] [3,1] [0,1] [4,2,3,0,3,3,4,3,4,3,2,1,0,1] t81 := by decide +kernel

lemma t81_no {A : F[X]} (nz : A≠0) (d : A.natDegree=8)
    (bad : A ∣ X^(2*8)+C (1:F)-X*C ((1:F)⁻¹)) : False := by
  apply certificate nz d _ t81_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((3:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (1:F)⁻¹=(1:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (4:F) = -(1:F) := by decide +kernel
  rw [z,map_neg]
  try rw [map_one]
  ring

def t82 : List Row := [
  ([0,0,0,0,0,1],[],[4,4,3,2,4,3,0,1,2,0,4,1,1,2,3,1],[3]),
  ([0,0,0,0,0,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,1],[1,4,1,1,4,4,2,2,0,0,3,2,4,2,4,1],[2,4,1,2,0,1,4,0,2,3]),
  ([0,0,1,3,3,1,0,0,0,0,0,0,0,2,4,2],[0,0,2,4,2,0,0,0,0,0,0,0,0,4,4,0,0,0,4,4,0,0,0,0,0,0,0,0,0,3,0,0,0,0,3],[1,1,2,0,3,2,3,3,1,3,4,4,1,1,1],[2,2,3,0,1,2,4,1,1,2,4,4,2,2,2]),
  ([0,2,3,2,2,1,4,1,4,4,3,2,3,2,3],[0,4,2,2,2,0,3,4,4,4,0,4,2,2,4,0,0,3,1,3,0,0,1,2,1,0,0,3,1,3,0,0,0,1,1,0,0,0,2,2,0,0,0,1,1,0,0,0,0,2,0,0,0,0,4,0,0,0,0,2],[2,2,3,2,3,0,2,1,3,4,3,2,3,1,0,4],[4,3,0,0,1,4,0,3,3,4,3,0,3]),
  ([0,2,4,4,0,0,3,1,1,4,4,0,1,4,2,1],[0,4,4,4,1,0,1,1,1,2,0,0,2,1,3,0,0,3,0,3,0,0,2,0,2,0,0,0,4,3,0,0,0,1,4,0,0,0,4,1,0,0,0,0,3,0,0,0,0,2,0,0,0,0,3],[0,4,1,2,1,2,3,4,2,3,4,4,4,3,1,2],[0,4,3,3,0,3,1,3,2,1,2,4,2,3,4]),
  ([0,4,4,2,3,3,2,3,1,1,0,1,1,3,1,2],[0,3,0,4,2,0,4,2,0,2,0,2,0,1,1,0,0,1,4,4,0,0,3,1,4,0,0,4,1,1,0,0,0,2,1,0,0,0,1,1,0,0,0,3,4,0,0,0,0,4,0,0,0,0,2,0,0,0,0,1],[3,2,4,4,2,3,1,2,4,0,4,4,3,2,4,3],[1,3,1,4,4,2,2,0,1,3,4,1,3,4,4]),
  ([0,3,2,0,0,3,1,1,1,2,0,2,0,2,3,1],[0,1,3,2,3,0,2,0,2,2,0,4,1,3,3,0,0,2,4,0,0,0,4,1,3,0,0,3,4,2,0,0,0,4,4,0,0,0,3,4,0,0,0,1,2,0,0,0,0,3,0,0,0,0,1,0,0,0,0,2],[3,3,0,3,4,3,2,1,4,4,0,4,1,4,2,2],[1,3,2,0,1,3,3,4,0,0,3,2,0,3,3]),
  ([0,2,3,1,1,4,3,1,4,1,2,1,4,4,3,2],[0,4,2,0,2,0,1,1,2,0,0,2,1,2,4,0,0,3,1,4,0,0,2,0,4,0,0,4,3,1,0,0,0,1,1,0,0,0,4,1,0,0,0,3,3,0,0,0,0,2,0,0,0,0,3,0,0,0,0,1],[3,3,3,1],[1,4,3,0,2,2,0,0,3,3,2,0,2,0,4])]

lemma t82_ok : check [2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] [3,3,3,1] [0,1] [0,2,3,1,2,2,2,4,2,3,1,3] t82 := by decide +kernel

lemma t82_no {A : F[X]} (nz : A≠0) (d : A.natDegree=8)
    (bad : A ∣ X^(2*8)+C (2:F)-X*C ((2:F)⁻¹)) : False := by
  apply certificate nz d _ t82_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((3:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (2:F)⁻¹=(3:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (2:F) = -(3:F) := by decide +kernel
  rw [z,map_neg]
  try rw [map_one]
  ring

def t83 : List Row := [
  ([0,0,0,0,0,1],[],[0,1,0,4,2,1,3,2,2,0,2,4,1,3],[]),
  ([0,0,0,0,0,0,0,0,0,2,2],[0,0,0,0,0,0,0,0,0,1],[0,1,3,1,3,2,0,0,0,3,2,0,4,1,3,3],[0,3,4,4,2,0,3,1]),
  ([0,0,1,3,3,1,0,0,0,0,0,0,0,3,1,3],[0,0,3,1,3,0,0,0,0,0,0,0,0,4,4,0,0,0,4,4,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2],[3,4,2,1,4,3,2,3,1,2,4,4,0,0,2],[4,3,1,3,4,0,4,4,1,3,2,2,0,2,4]),
  ([0,3,2,3,3,4,1,4,1,1,4,3,2,3,2,1],[0,4,2,2,2,0,3,4,4,4,0,4,2,2,4,0,0,2,4,2,0,0,4,3,4,0,0,2,4,2,0,0,0,1,1,0,0,0,2,2,0,0,0,1,1,0,0,0,0,3,0,0,0,0,1,0,0,0,0,3],[4,3,3,0,2,4,0,4,0,1,1,2,2,2,0,1],[2,4,3,4,1,1,3,2,0,3,3,1,4,2]),
  ([0,3,4,0,1,0,2,2,3,1,0,1,0,3,2,1],[0,4,3,2,1,0,1,0,4,4,0,3,2,2,4,0,0,2,2,4,0,0,3,2,0,0,0,4,2,4,0,0,0,1,0,0,0,0,4,2,0,0,0,2,4,0,0,0,0,3,0,0,0,0,2,0,0,0,0,1],[0,1,4,4,1,3,1,1,3,0,1,2,2,4,3,2],[0,4,2,1,4,4,3,0,2,1,3,1,0,2,1]),
  ([0,3,2,1,0,1,2,1,3,1,1,1,4,0,1,4],[0,4,2,1,4,0,1,2,2,1,0,3,4,1,2,0,0,2,4,4,0,0,3,3,3,0,0,4,3,0,0,0,0,1,1,0,0,0,4,0,0,0,0,2,2,0,0,0,0,3,0,0,0,0,2,0,0,0,0,1],[3,0,4,3,2,4,1,0,1,0,1,3,2,3,2,1],[4,1,0,4,1,4,0,0,3,2,4,0,4,4,3]),
  ([0,0,3,3,2,0,1,2,2,4,0,4,3,4,4],[0,0,4,0,1,0,3,3,3,4,0,2,2,0,2,0,0,0,2,3,0,0,4,0,4,0,0,1,0,0,0,0,0,0,1,0,0,0,2,3,0,0,0,3,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,4],[2,4,2,4,3,0,0,0,2,3,0,0,1,3,2,3],[1,0,4,3,1,2,2,1,3,2,0,3,2,4]),
  ([0,4,1,2,1,1,4,3,3,3,2,0,4,3,1],[0,2,1,0,3,0,2,2,2,2,0,0,2,2,1,0,0,1,2,3,0,0,1,0,1,0,0,0,1,0,0,0,0,3,3,0,0,0,3,2,0,0,0,0,3,0,0,0,0,4,0,0,0,0,4],[3,2,4,3,3,1,0,1],[4,4,1,1,1,3,2,4,2,1,3,1,1,3])]

lemma t83_ok : check [3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] [3,2,4,3,3,1,0,1] [0,1] [4,0,1,3,3,2,4,1,3] t83 := by decide +kernel

lemma t83_no {A : F[X]} (nz : A≠0) (d : A.natDegree=8)
    (bad : A ∣ X^(2*8)+C (3:F)-X*C ((3:F)⁻¹)) : False := by
  apply certificate nz d _ t83_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((3:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (3:F)⁻¹=(2:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (3:F) = -(2:F) := by decide +kernel
  rw [z,map_neg]
  try rw [map_one]
  ring

def t84 : List Row := [
  ([0,0,0,0,0,1],[],[0,4,1,3,2,1,1,3,0,3,2,4,3,2,1],[]),
  ([0,0,0,0,0,0,0,0,0,1,4],[0,0,0,0,0,0,0,0,0,1],[2,0,2,0,0,0,4,4,2,1,1,0,3,1,2,4],[2,2,3,4,2,4,4,4,4]),
  ([0,0,4,3,2,1,0,0,0,0,0,0,0,1,3,1],[0,0,4,2,4,0,0,0,0,0,0,0,0,1,4,0,0,0,4,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,4],[4,3,1,1,3,1,2,3,0,1,3,4,3,4,0,2],[4,4,2,4,0,3,1,1,4,4,0,3,1,4,4]),
  ([0,1,1,1,3,4,3,3,3,4,1,1,1,1,1,4],[0,1,2,3,1,0,3,1,4,3,0,1,2,3,4,0,0,1,3,1,0,0,3,4,3,0,0,1,3,1,0,0,0,1,4,0,0,0,3,2,0,0,0,1,4,0,0,0,0,1,0,0,0,0,3,0,0,0,0,1],[3,1,0,2,4,3,2,3,0,0,4,2,1,3,2,3],[3,4,0,0,3,4,0,1,1,0,0,3,3,2,3]),
  ([0,1,2,1,1,1,1,2,1,2,0,4,0,0,2],[0,1,3,4,0,0,1,3,4,1,0,4,4,4,1,0,0,1,4,3,0,0,1,4,3,0,0,4,3,2,0,0,0,1,0,0,0,0,1,0,0,0,0,4,2,0,0,0,0,1,0,0,0,0,1,0,0,0,0,4],[2,2,4,4,3,2,2,3,3,0,0,2,4,3,0,3],[2,4,2,1,0,4,2,1,1,2,4,1,4,1]),
  ([0,0,0,2,2,2,2,1,1,3,0,0,0,2,2,2],[0,0,0,2,4,0,2,3,4,2,0,0,0,2,4,0,0,0,0,2,0,0,2,0,4,0,0,0,0,2,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],[2,0,4,2,0,2,4,1,1,0,0,0,4,4,1,4],[2,4,0,2,3,2,4,4,3,2,3,4,2,1,1]),
  ([0,2,2,3,2,1,2,2,3,2,1,2,2,0,3],[0,2,4,2,4,0,2,4,2,4,0,2,4,4,2,0,0,2,1,3,0,0,2,1,3,0,0,2,1,0,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,0,2,0,0,0,0,2,0,0,0,0,2],[1,0,2,3,4,1,3,0,0,4,1,4,0,0,3],[1,4,2,0,0,3,1,1,0,4,2,0,3,2]),
  ([0,0,1,4,1,1,3,0,0,4,0,0,2,1,4,1],[0,0,1,0,1,0,3,3,3,2,0,0,2,3,2,0,0,0,1,1,0,0,3,1,4,0,0,0,2,0,0,0,0,0,1,0,0,0,3,4,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3],[4,4,2,0,0,1],[4,4,0,3,3,1,1,2,2,2,0,3,2,3])]

lemma t84_ok : check [4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] [4,4,2,0,0,1] [0,1] [1,4,2,3,0,3,4,3,2,1] t84 := by decide +kernel

lemma t84_no {A : F[X]} (nz : A≠0) (d : A.natDegree=8)
    (bad : A ∣ X^(2*8)+C (4:F)-X*C ((4:F)⁻¹)) : False := by
  apply certificate nz d _ t84_ok (by rfl) (by decide)
  · intro z
    have j := congrArg (eval (0:F)) z
    simp only [pol,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at j
    exact (by decide : ((4:ℕ):F) ≠ 0) j
  convert bad using 1
  have t : (4:F)⁻¹=(4:F) := by decide +kernel
  rw [t]
  norm_num [pol]
  have z : (1:F) = -(4:F) := by decide +kernel
  have n : (4:F)= -1 := by decide
  rw [n,map_neg,map_one]
  try rw [map_one]
  ring

end
end LUSmallNorm
local instance luSmallPrimeForJoint : Fact (Nat.Prime 5) := ⟨by decide⟩

open Polynomial LUCurve in
theorem lu_joint_zero_head_obstruction {m r : ℕ} (sizes : (m=13 ∧ r=6) ∨ (m=15 ∧ r=7))
    {Q U : (ZMod 5)[X]} (dq : Q.natDegree=m)
    (hq : Low (Q-X^m) (m-r)) (hu : Low U (m-r)) :
    ¬ Q ∣ X*U*(X^m-U)-C (-1) := by
  intro root
  obtain ⟨_,V,J,lv,_,nz,ds,_,eq⟩ := lu_joint_zero_head_limit
    (by decide : (-1:ZMod 5)≠0) (by omega) dq hq hu root
  have c := eq_C_of_natDegree_eq_zero (show J.natDegree=0 by omega)
  let z := J.coeff 0
  have cz : z≠0 := by intro t;apply nz;unfold z at t;rw [c,t,map_zero]
  rw [c,show m+1=2*(m-r) by omega] at eq
  obtain ⟨A,a,d,b⟩ := LUSmallNorm.half cz (by omega) hu lv eq
  have cases' : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := (by decide : ∀ v : ZMod 5, v≠0 → v=1 ∨ v=2 ∨ v=3 ∨ v=4) z cz
  rcases (show m-r=7 ∨ m-r=8 by omega) with v|v <;> rw [v] at d b <;>
    rcases cases' with q|q|q|q <;> rw [q] at b
  · exact LUSmallNorm.t71_no a d b
  · exact LUSmallNorm.t72_no a d b
  · exact LUSmallNorm.t73_no a d b
  · exact LUSmallNorm.t74_no a d b
  · exact LUSmallNorm.t81_no a d b
  · exact LUSmallNorm.t82_no a d b
  · exact LUSmallNorm.t83_no a d b
  · exact LUSmallNorm.t84_no a d b
