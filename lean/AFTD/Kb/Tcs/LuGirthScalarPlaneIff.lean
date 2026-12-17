import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthTwoArmsIff
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.V

/-!
# lu_girth_scalar_plane_iff

Topic: graphs   Node: 9cc11962ef8e

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Independent local continued fractions and the two-column test for girth. Experiment 65004 with lu_arm_incidence.

Fix k and j nonnegative, m=k+1+j+1, n=2m+1 and a finite field of odd order. The girth at dimension 2n−4 is 2n exactly when LUJoined.meets holds. This also suffices at dimension 2n−5. Independently take two local histories as in LUJoined.arm at k and j with data (g,A,E,R) and (h,B,H,T). Set S=Xg+E and V=Xh+H. The remaining condition is that X^m−SV−Xgh can be written as a linear combination of (A+R)V+hA and (B+T)S+gB with both coefficients nonzero. This includes the case of dependent polynomials.
-/

namespace LUJoined
open Polynomial
def meets (F : Type) [Field F] (k j : ℕ) : Prop :=
  ∃ (p A E R t B H T : F[X]), arm k p A E R ∧ arm j t B H T ∧
    let g := X^k+p
    let h := X^j+t
    let S := X*g+E
    let V := X*h+H
    ∃ a b : F, a≠0 ∧ b≠0 ∧ X^(k+1+(j+1))-S*V-X*g*h =
      C a*((A+R)*V+h*A) + C b*((B+T)*S+g*B)
end LUJoined
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
namespace LUJoined
open Polynomial LUPivotNorm LUGlue LUCurve LUGap LUCover
variable {F : Type} [Field F] {a b c y z : F} {P Q W g p A E R : F[X]} {k n : ℕ}
noncomputable section
def subst (c : F) : F[X] →ₐ[F] F[X] := aeval (C c*X)
@[simp] lemma subst_C (c u : F) : subst c (C u)=C u := by simp [subst]
@[simp] lemma subst_X (c : F) : subst c X=C c*X := by simp [subst]

lemma invert (hc : c≠0) (D : F[X]) : subst c⁻¹ (subst c D)=D := by
  have eq : (subst c⁻¹).comp (subst c) = AlgHom.id F F[X] := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply,subst_X,map_mul,subst_C,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  exact DFunLike.congr_fun eq D

lemma under (c : F) (u : Low P n) : Low (subst c P) n := by
  by_cases p : P=0
  · intro i _;simp [p]
  apply low_of_deg
  change (P.comp (C c*X)).natDegree < n
  refine natDegree_comp_le.trans_lt ?_
  have d := natDegree_mul_le (p:=C c) (q:=X)
  rw [natDegree_X,natDegree_C,zero_add] at d
  exact (Nat.mul_le_mul_left _ d).trans_lt (by simpa using u.deg p)

lemma times (a : F) (u : Low P n) : Low (C a*P) n := by
  intro i hi
  rw [coeff_C_mul,u i hi,mul_zero]

lemma rescale_test (ha : a≠0) (hc : c≠0) (hd : Q.natDegree=W.natDegree)
    (eq : Q=C b*subst c W) (t : splitTest W P n) :
    splitTest Q (C a*subst c P) n := by
  refine ⟨by rw [hd];exact t.1,?_⟩
  intro i j ij le f g lf lg div
  obtain ⟨D,e⟩ := div
  have e' := congrArg (subst c⁻¹) e
  simp only [map_sub,map_mul,eq,subst_C,invert hc] at e'
  obtain ⟨f0,g0⟩ := t.2 i j (by omega) le (subst c⁻¹ f) (C a*subst c⁻¹ g)
    (under _ lf) (times _ (under _ lg)) ⟨C b*subst c⁻¹ D,by linear_combination e'⟩
  have inj : Function.Injective (subst c⁻¹) := by
    intro r s h
    have k := congrArg (subst c) h
    have f (u : F[X]) : subst c (subst c⁻¹ u)=u := by
      simpa using invert (inv_ne_zero hc) u
    rwa [f,f] at k
  exact ⟨inj (by rw [f0,map_zero]),inj (by rw [(mul_eq_zero.mp g0).resolve_left (C_ne_zero.mpr ha),map_zero])⟩

lemma rescale_history (ha : a≠0) (hc : c≠0) (hd : Q.natDegree=W.natDegree)
    (eq : Q=C b*subst c W) (t : history n W P) :
    history n Q (C a*subst c P) := by
  refine ⟨rescale_test ha hc hd eq t.1,?_⟩
  rw [show X*(C a*subst c P)=C (a/c)*subst c (X*P) by
    rw [map_mul,subst_X]
    have e : C (a/c)*C c=C a := by rw [←map_mul,div_mul_cancel₀ _ hc]
    linear_combination -X*subst c P*e]
  exact rescale_test (div_ne_zero ha hc) hc hd eq t.2

lemma scale (hc : c≠0) (ha : a≠0) (u : arm k p A E R) :
    arm k (C (c^k)⁻¹ * subst c p) (C a * subst c A) (C a⁻¹ * subst c E)
      (C (c^(k+1)) * subst c R) ∧
    X^k+C (c^k)⁻¹ * subst c p=C (c^k)⁻¹*subst c (X^k+p) := by
  obtain ⟨lp,la,le',e,h⟩ := u
  have a1 : C (c^k)⁻¹*C (c^k)=1 := by rw [←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hc),map_one]
  have g : X^k+C (c^k)⁻¹ * subst c p=C (c^k)⁻¹*subst c (X^k+p) := by
    rw [map_add,map_pow,subst_X,mul_pow,←map_pow,mul_add,←mul_assoc,a1,one_mul]
  have w : X*(X^k+C (c^k)⁻¹ * subst c p)=C (c^(k+1))⁻¹*subst c (X*(X^k+p)) := by
    rw [g,map_mul,subst_X]
    have h1 : C (c^(k+1))⁻¹*C c=C (c^k)⁻¹ := by
      rw [←map_mul,pow_succ,mul_inv]
      congr 1
      field_simp
    linear_combination -X*subst c (X^k+p)*h1
  have pg := times (c^k)⁻¹ (under c lp)
  refine ⟨⟨pg,times _ (under c la),times _ (under c le'),?_,?_⟩,g⟩
  · rw [w,mul_mul_mul_comm,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hc),map_one,one_mul,
      ←map_mul,e,map_add,map_one,map_mul,mul_mul_mul_comm (C a),←map_mul C a a⁻¹,mul_inv_cancel₀ ha,map_one,one_mul]
  apply rescale_history ha hc _ w h
  rw [natDegree_mul X_ne_zero (mon pg).1.ne_zero,natDegree_mul X_ne_zero (mon lp).1.ne_zero,
    (mon pg).2,(mon lp).2]

lemma one_side (hc : c≠0) (hy : y≠0) (u : arm k p A E R) :
    let I := C (c^(k+1))⁻¹
    ∃ (p' A' E' R' : F[X]) (s : F), arm k p' A' E' R' ∧ s≠0 ∧
      X^k+p'=I*C c*subst c (X^k+p) ∧
      X*(X^k+p')+E'=I*subst c (X*(X^k+p)+C y*E) ∧
      C s*(A'+R')=I*subst c (A+C y*R) ∧ C s*A'=I*subst c A := by
  intro I
  let t := c^(k+1)
  let a := t/y
  let s := t⁻¹/a
  have tn : t≠0 := pow_ne_zero _ hc
  have an : a≠0 := div_ne_zero tn hy
  have sn : s≠0 := div_ne_zero (inv_ne_zero tn) an
  have ta : C s*C a=I := by rw [←map_mul,show s*a=t⁻¹ from div_mul_cancel₀ _ an]
  have tv : C s*C t=I*C y := by
    change C s*C t=C t⁻¹*C y
    rw [←map_mul,←map_mul]
    congr 1
    unfold s a;field_simp
  have ia : C a⁻¹=I*C y := by
    change C a⁻¹=C t⁻¹*C y
    rw [←map_mul,show a⁻¹=t⁻¹*y by unfold a;field_simp]
  obtain ⟨v,g⟩ := scale hc an u
  have g0 : C (c^k)⁻¹=I*C c := by
    unfold I
    rw [←map_mul,pow_succ,mul_inv]
    congr 1
    field_simp
  refine ⟨_,_,_,_,s,v,sn,by rw [g,g0],?_,?_,?_⟩
  · rw [g,g0,ia]
    simp only [map_add,map_mul,subst_C,subst_X]
    ring
  · change C s*(C a*subst c A + C t*subst c R)=_
    rw [mul_add,←mul_assoc,ta,←mul_assoc (C s),tv,map_add,map_mul,subst_C];ring
  rw [←mul_assoc,ta]

lemma shrink {j : ℕ} (u : fits F k j) : meets F k j := by
  obtain ⟨p,A,E,R,t,B,H,T,y,z,c,l,r,hy,hz,hc,e⟩ := u
  obtain ⟨p',A',E',R',a,l',ha,gl,sl,al,bl⟩ := one_side hc hy l
  obtain ⟨t',B',H',T',b,r',hb,gr,sr,ar,br⟩ := one_side hc hz r
  refine ⟨p',A',E',R',t',B',H',T',l',r',a,b,ha,hb,?_⟩
  dsimp only at e ⊢
  let I : F[X] := C (c^(k+1))⁻¹
  let J : F[X] := C (c^(j+1))⁻¹
  have top : I*J*subst c (X^(k+1+(j+1)))=X^(k+1+(j+1)) := by
    rw [map_pow,subst_X,mul_pow,←map_pow,←mul_assoc]
    dsimp [I,J]
    rw [←map_mul,←map_mul,pow_add c (k+1) (j+1),←mul_inv,inv_mul_cancel₀ (mul_ne_zero
      (pow_ne_zero _ hc) (pow_ne_zero _ hc)),map_one,one_mul]
  rw [mul_add (C a),mul_add (C b),←mul_assoc (C a),al,mul_left_comm (C a) _ A',bl,
      ←mul_assoc (C b),ar,mul_left_comm (C b) _ B',br,←top,e,sl,sr,gl,gr]
  simp only [map_add,map_mul,subst_C,subst_X]
  dsimp only [I,J]
  ring

lemma units (ha : a≠0) (u : arm k p A E R) :
    arm k p (C a*A) (C a⁻¹*E) R := by
  have e := (scale (one_ne_zero : (1:F)≠0) ha u).1
  have one : subst (1:F)=AlgHom.id F F[X] := by apply Polynomial.algHom_ext;simp
  simpa [one] using e

lemma expand_plane {j : ℕ} (u : meets F k j) : fits F k j := by
  obtain ⟨p,A,E,R,t,B,H,T,l,r,a,b,ha,hb,e⟩ := u
  refine ⟨p,_,_,R,t,_,_,T,a,b,1,units ha l,units hb r,ha,hb,one_ne_zero,?_⟩
  dsimp only at e ⊢
  rw [←mul_assoc (C a) (C a⁻¹),←map_mul,mul_inv_cancel₀ ha,map_one,one_mul,
    ←mul_assoc (C b) (C b⁻¹),←map_mul,mul_inv_cancel₀ hb,map_one,one_mul]
  linear_combination e

end
end LUJoined

open LUJoined in
theorem lu_girth_scalar_plane_iff {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (k j : ℕ) :
    let n := 2*(k+1+(j+1))+1
    ((lazebnik_ustimenko_lambda_graph F (2*n-4)).girth = 2*n ↔ meets F k j) ∧
    (meets F k j → (lazebnik_ustimenko_lambda_graph F (2*n-5)).girth = 2*n) := by
  have q := lu_girth_two_arms_iff h2 k j
  exact ⟨q.1.trans ⟨shrink,expand_plane⟩,fun h => q.2 (expand_plane h)⟩
