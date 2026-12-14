import AFTD.Prelude
import AFTD.Kb.Tcs.LuFrobeniusKernelDescent
import AFTD.Kb.Tcs.LuDeterminantScreenTransfer
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuGirthOfSieveRemainder
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C

/-!
# lu_cofactor_determinant_iff

Topic: graphs   Node: 65b3b7d540d7

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Exact flags with extra cofactor rows, extending the sufficient prime sieve of lu_determinant_screen_transfer.

For finite fields E/F of degree j>0 take a nonzero cofactor D and any polynomial Z. Write e=n mod 2, c=1−e, h=floor(n/2). Let x≠0 and y in E satisfy the quadratic relation for v=x^e y. For r≤2(deg D+j)+c the product LUExact.full of the two determinant families at x,v is nonzero exactly when both LUFlag.passes tests hold, at X^c D,Z,x,y through ceil(r/2) and at D,X^e Z,x,v through floor(r/2).
-/

namespace LUExact
open Polynomial Finset Classical LUCount LUMark LUPoly LUDet LUFlag LUCurve LUGap
noncomputable section

variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {K : F} {n j a b s d r : ℕ} {x y v : E} {R Z P f g : F[X]}

def code (u : Fin a → F) : F[X] := ∑ i : Fin a, X^(i:ℕ)*C (u i)

lemma coeff_code (u : Fin a → F) (i : ℕ) :
    (code u).coeff i = if h : i<a then u ⟨i,h⟩ else 0 := by
  simp only [code,finsetSum_coeff,coeff_mul_C,coeff_X_pow,ite_mul,one_mul,zero_mul]
  split_ifs with h
  · rw [sum_eq_single (⟨i,h⟩ : Fin a)]
    · simp
    · intro k _ hk
      have : (k:ℕ)≠i := fun e => hk (Fin.ext e)
      simp [this,Ne.symm this]
    · simp
  · exact sum_eq_zero fun k _ => by
      have : (k:ℕ)≠i := by omega
      simp [this,Ne.symm this]

lemma low_code (u : Fin a → F) : Low (code u) a :=
  fun i hi => (coeff_code u i).trans (dif_neg (not_lt.mpr hi))

lemma code_inv (hf : Low f a) : code (fun i : Fin a => f.coeff i) = f := by
  ext i
  rw [coeff_code]
  split_ifs with h
  · rfl
  · exact (hf _ (by omega)).symm

lemma code_zero {u : Fin a → F} (h : code u=0) (i : Fin a) : u i=0 := by
  simpa [coeff_code,i.isLt] using congrArg (fun w : F[X] => w.coeff i) h

abbrev Ix (a b : ℕ) := Fin a ⊕ Fin b

def ground (Z : F[X]) (a b : ℕ) : Ix a b → F[X] :=
  Sum.elim (fun i => X^(i:ℕ)) (fun i => -Z*X^(i:ℕ))

def row (x y : E) (s a b : ℕ) : Ix a b → E :=
  Sum.elim (fun i => x^s*x^(i:ℕ)) (fun i => -y*x^(i:ℕ))

lemma ground_eq (Z : F[X]) (u : Ix a b → F) :
    ∑ l, ground Z a b l*C (u l) =
      code (fun i => u (.inl i)) - Z*code (fun i => u (.inr i)) := by
  rw [Fintype.sum_sum_type]
  simp only [ground,Sum.elim_inl,Sum.elim_inr,code,mul_assoc,←Finset.mul_sum,neg_mul,sub_eq_add_neg,Finset.sum_neg_distrib]

lemma eval_eq (x y : E) (s : ℕ) (u : Ix a b → F) :
    ∑ l, row x y s a b l*algebraMap F E (u l) =
      x^s*aeval x (code (fun i => u (.inl i))) - y*aeval x (code (fun i => u (.inr i))) := by
  rw [Fintype.sum_sum_type]
  simp only [row,Sum.elim_inl,Sum.elim_inr,code,map_sum,map_mul,map_pow,aeval_X,aeval_C,
    mul_assoc,←Finset.mul_sum,neg_mul,sub_eq_add_neg,Finset.sum_neg_distrib]

lemma residue {I : Type} [Fintype I] (hr : R≠0) (t : I → F[X]) (u : I → F) :
    R ∣ ∑ l, t l*C (u l) ↔ ∀ i < R.natDegree, ∑ l, (t l%R).coeff i * u l=0 := by
  let W := ∑ l, (t l%R)*C (u l)
  have coeff (i : ℕ) : W.coeff i=∑ l, (t l%R).coeff i*u l := by
    simp only [W,finsetSum_coeff,coeff_mul_C]
  have dv : R ∣ (∑ l, t l*C (u l))-W := by
    unfold W
    rw [←sum_sub_distrib]
    apply Finset.dvd_sum
    intro l _
    rw [←sub_mul]
    exact dvd_mul_of_dvd_left (LUPoly.rem (t l) R) _
  have hw : Low W R.natDegree := by
    intro i hi
    rw [coeff]
    apply sum_eq_zero
    intro l _
    have h : Low (t l%R) R.natDegree :=
      (degree_lt_iff_coeff_zero ..).mp (by rw [←degree_eq_natDegree hr];exact degree_mod_lt _ hr)
    rw [h i hi,zero_mul]
  constructor
  · intro h i _
    have d := dvd_sub h dv
    rw [sub_sub_cancel] at d
    rw [←coeff,LUHeads.from_low hw (degree_eq_natDegree hr) d,coeff_zero]
  · intro h
    have u : W=0 := by
      ext i
      rw [coeff_zero]
      rcases lt_or_ge i R.natDegree with l|l
      · exact (coeff i).trans (h i l)
      · exact hw i l
    rwa [u,sub_zero] at dv

def mat (n j s a b : ℕ) (K : F) (R Z : F[X]) : Matrix (Ix a b) (Ix a b) (Quad n K) :=
  let incl := algebraMap F[X] (Quad n K)
  let u : Ix a b → Quad n K := Sum.elim
    (fun l => incl (X^s*X^(l:ℕ))) (fun l => -QuadraticAlgebra.omega*incl (X^(l:ℕ)))
  fun i l =>
    let t := (finSumFinEquiv i).val
    if t<j then u l ^ (Nat.card F^t)
    else incl (C ((ground Z a b l%R).coeff (t-j)))

def matAt (j s a b : ℕ) (R Z : F[X]) (x v : E) : Matrix (Ix a b) (Ix a b) E :=
  fun i l =>
    let t := (finSumFinEquiv i).val
    if t<j then row x v s a b l ^ (Nat.card F^t)
    else algebraMap F E ((ground Z a b l%R).coeff (t-j))

lemma at_eq (hv : v^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*v) :
    (ev x v hv).mapMatrix (mat n j s a b K R Z)=matAt j s a b R Z x v := by
  ext i l
  change ev x v hv (mat n j s a b K R Z i l)=_
  cases l <;> simp only [mat,matAt,row,apply_ite (ev x v hv),
    Sum.elim_inl,Sum.elim_inr,map_pow,map_mul,map_neg,ev_scalar,ev_omega,aeval_C,aeval_X]

lemma rotates (he : Module.finrank F E=j) (hj : 0<j) (ha : a+b=R.natDegree+j)
    (i : Ix a b) :
    ∃ l, ∀ k, matAt j s a b R Z x v i k =
      FiniteField.frobeniusAlgHom F E (matAt j s a b R Z x v l k) := by
  let t := (finSumFinEquiv i).val
  by_cases hi : t<j
  · let l : Fin (a+b) := ⟨if t=0 then j-1 else t-1,by split <;> omega⟩
    refine ⟨finSumFinEquiv.symm l,fun k => ?_⟩
    have l' : (l:ℕ)<j := by simp only [l]; split <;> omega
    simp only [matAt,Equiv.apply_symm_apply,show (finSumFinEquiv i).val=t from rfl,
      if_pos hi,if_pos l',FiniteField.coe_frobeniusAlgHom,←pow_mul,
      ←Nat.card_eq_fintype_card,←pow_succ]
    by_cases h : t=0
    · have q : (l:ℕ)+1 = j := by simp [l,h];omega
      rw [q,←he,←Module.natCard_eq_pow_finrank,h,pow_zero,pow_one,Nat.card_eq_fintype_card,
        FiniteField.pow_card]
    · rw [show (l:ℕ)+1=t by simp [l,h];omega]
  · refine ⟨i,fun k => ?_⟩
    simp only [matAt,show (finSumFinEquiv i).val=t from rfl,if_neg hi,AlgHom.commutes]

lemma null (hj : 0<j) (ha : a+b=R.natDegree+j) (hr : R≠0) (u : Ix a b → F) :
    (matAt j s a b R Z x v).mulVec (fun k => algebraMap F E (u k))=0 ↔
      R ∣ code (fun i => u (.inl i)) - Z*code (fun i => u (.inr i)) ∧
      x^s*aeval x (code (fun i => u (.inl i))) = v*aeval x (code (fun i => u (.inr i))) := by
  rw [←ground_eq, residue hr]
  conv_rhs => arg 2; rw [←sub_eq_zero,←eval_eq]
  constructor
  · intro h
    constructor
    · intro t ht
      let l : Fin (a+b) := ⟨j+t,by omega⟩
      have z := congrFun h (finSumFinEquiv.symm l)
      apply (algebraMap F E).injective
      simp only [Matrix.mulVec,dotProduct,matAt,Equiv.apply_symm_apply,l,not_lt.mpr
        (Nat.le_add_right j t),if_false,Nat.add_sub_cancel_left,Pi.zero_apply] at z
      simpa only [map_sum,map_mul,map_zero] using z
    · let l : Fin (a+b) := ⟨0,by omega⟩
      have z := congrFun h (finSumFinEquiv.symm l)
      simpa only [Matrix.mulVec,dotProduct,matAt,Equiv.apply_symm_apply,l,
        if_pos hj,pow_zero,pow_one,Pi.zero_apply] using z
  · rintro ⟨d,h⟩
    ext i
    simp only [Matrix.mulVec,dotProduct,matAt,Pi.zero_apply]
    by_cases k : (finSumFinEquiv i).val<j
    · simp only [if_pos k]
      exact frob_sum _ u h _
    · have w := (finSumFinEquiv i).isLt
      have z := congrArg (algebraMap F E) (d ((finSumFinEquiv i).val-j) (by omega))
      simpa only [if_neg k,map_sum,map_mul,map_zero] using z

lemma step (he : Module.finrank F E=j) (hj : 0<j) (ha : a+b=R.natDegree+j) (hr : R≠0)
    (hv : v^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*v)
    (hy : v=x^s*y) (hx : x≠0) :
    ev x v hv (mat n j s a b K R Z).det ≠ 0 ↔
    ∀ f g : F[X], Low f a → Low g b → R ∣ f-Z*g → aeval x f=y*aeval x g → f=0 ∧ g=0 := by
  rw [RingHom.map_det,at_eq hv,lu_frobenius_kernel_descent _ (rotates he hj ha)]
  constructor
  · intro h f g hf hg d r
    let u : Ix a b → F := Sum.elim (fun i => f.coeff i) (fun i => g.coeff i)
    have z : u=0 := by
      apply h
      rw [null hj ha hr]
      simp only [u,Sum.elim_inl,Sum.elim_inr,code_inv hf,code_inv hg,hy,mul_assoc,r,and_true]
      exact d
    constructor
    · ext i
      rw [coeff_zero]
      by_cases t : i<a
      · exact congrFun z (.inl ⟨i,t⟩)
      exact hf i (by omega)
    · ext i
      rw [coeff_zero]
      by_cases t : i<b
      · exact congrFun z (.inr ⟨i,t⟩)
      exact hg i (by omega)
  · intro h u hu
    rw [null hj ha hr,hy,mul_assoc,mul_right_inj' (pow_ne_zero s hx)] at hu
    obtain ⟨u1,u2⟩ := h _ _ (low_code _) (low_code _) hu.1 hu.2
    funext i
    cases i with
    | inl i => exact code_zero u1 i
    | inr i => exact code_zero u2 i

def bundle (n j s r : ℕ) (K : F) (R Z : F[X]) : Quad n K :=
  ∏ b ∈ range (r+1), (mat n j s (R.natDegree+j-b) b K R Z).det

lemma bundle_eq (he : Module.finrank F E=j) (hj : 0<j) (hr : R≠0) (h : r ≤ R.natDegree+j)
    (hv : v^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*v)
    (hy : v=x^s*y) (hx : x≠0) :
    ev x v hv (bundle n j s r K R Z) ≠ 0 ↔ passes j r R Z x y := by
  rw [bundle,map_prod,prod_ne_zero_iff]
  constructor
  · intro t
    refine ⟨h,?_⟩
    intro a b hab hb
    have k := t b (mem_range.mpr (by omega))
    rw [show R.natDegree+j-b=a by omega] at k
    exact (step he hj hab hr hv hy hx).mp k
  · intro t b hb
    have := mem_range.mp hb
    exact (step he hj (by omega) hr hv hy hx).mpr (t.2 _ _ (by omega) (by omega))

def full (n j r : ℕ) (K : F) (D Z : F[X]) : Quad n K :=
  bundle n j (n%2) ((r+1)/2) K (X^LUCount.c n*D) Z *
  bundle n j 0 (r/2) K D (X^(n%2)*Z)

end
end LUExact

open Polynomial LUDet LUFlag LUExact LUCount in
theorem lu_cofactor_determinant_iff {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n j r : ℕ} {D Z : F[X]} {x y : E} {K : F}
    (he : Module.finrank F E=j) (hj : 0<j) (hd : D≠0)
    (hr : r ≤ 2*(D.natDegree+j)+LUCount.c n)
    (hv : (x^(n%2)*y)^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*(x^(n%2)*y))
    (hx : x≠0) :
    ev x (x^(n%2)*y) hv (full n j r K D Z) ≠ 0 ↔
      passes j ((r+1)/2) (X^LUCount.c n*D) Z x y ∧
      passes j (r/2) D (X^(n%2)*Z) x (x^(n%2)*y) := by
  have d := mul_ne_zero (pow_ne_zero (LUCount.c n) (X_ne_zero (R:=F))) hd
  have t : (X^LUCount.c n*D).natDegree=LUCount.c n+D.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hd,natDegree_X_pow]
  have e : LUCount.c n≤1 := Nat.sub_le _ _
  rw [full,map_mul,mul_ne_zero_iff,bundle_eq he hj d (by omega) hv rfl hx,
    bundle_eq he hj hd (by omega) hv (by rw [pow_zero,one_mul]) hx]
