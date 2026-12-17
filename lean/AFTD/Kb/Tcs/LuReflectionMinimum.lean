import AFTD.Prelude
import AFTD.Kb.Tcs.LuReflectedHalvesIff
import AFTD.Kb.Tcs.LuPowerReflection
import AFTD.Kb.Tcs.LuJointMatchingEnds
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_reflection_minimum

Topic: graphs   Node: e799cb53ddfc

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Weighted transfers in the local quotient. See also experiments 65052 and 65069.

Over a finite field, take d≥2. Modulo X^d, if the product of the transfers with rows (X,−a),(1,0) of a list of nonzero weights is any scalar multiple over the ground field of the matrix J with rows (1,−X),(0,−1), the list has at least 2d+2 entries.
-/

set_option maxHeartbeats 4700000
set_option maxRecDepth 5700
namespace LUMinimal
open LUEnds Polynomial Matrix LUCurve LUHeads LUTight LUPhase
noncomputable section
variable {F R : Type} [Field F] [CommRing R] {d : ℕ}
def rad (a b : R) : Two R := !![a,0;0,b]

lemma jj (x : R) : rev x * rev x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rev,Matrix.mul_apply,Fin.sum_univ_two]

lemma remove (x a b : R) :
    (gen x a).adjugate * rev x * (gen x b).adjugate * rev x = rad a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,gen,rev,rad,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma removePair (x a b c : R) (A B : Two R)
    (h : gen x a*A*(rev x*B.adjugate*rev x)*gen x b = c • rev x) :
    (a*b*B.det) • (A*rev x) = c • (rad a b*B) := by
  have det (u : R) : (gen x u).det=u := by simp [gen,det_fin_two]
  have t := congrArg (fun T : Two R => (gen x a).adjugate*T*(gen x b).adjugate*rev x*B) h
  simp only [Matrix.mul_smul,Matrix.smul_mul,remove] at t
  simp only [←mul_assoc] at t
  rw [adjugate_mul,det,mul_assoc _ (gen x b),mul_adjugate,det] at t
  simp only [Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one] at t
  rw [mul_assoc _ (rev x) (rev x),jj,mul_one,mul_assoc _ B.adjugate B,
    adjugate_mul,Matrix.mul_smul,mul_one,smul_smul,smul_smul] at t
  rw [mul_comm a b]
  exact t

def rel (d : ℕ) (u v : List F) (r s : F) : Prop :=
  word d u*rev (LUEnds.point F d)=rad (embed F d r) (embed F d s)*word d v

lemma plainRel [Fintype F] {u v : List F} {c : F} (nv : v.prod≠0)
    (h : word d (u++v.reverse)=embed F d c • rev (LUEnds.point F d)) :
    rel d u v (c/v.prod) (c/v.prod) := by
  let x := LUEnds.point F d
  let f := embed F d
  have i : f (v.prod⁻¹)*f v.prod=1 := by rw [←map_mul,inv_mul_cancel₀ nv,map_one]
  have k : word d u * (rev x*(word d v).adjugate*rev x) = f c • rev x := by
    unfold word at h
    rw [cat,backwards] at h
    exact h
  have b := congrArg (fun T => T * rev x * word d v) k
  rw [mul_assoc (word d u),mul_assoc _ (rev x) (rev x),jj,mul_one,
    ←mul_assoc,mul_assoc _ (word d v).adjugate,adjugate_mul,det_word,Matrix.mul_smul,mul_one,
    Matrix.smul_mul,jj,Matrix.smul_mul,one_mul] at b
  change f v.prod • (word d u*rev x)= f c • word d v at b
  have r : rad (f (c/v.prod)) (f (c/v.prod))=(f (v.prod⁻¹)*f c) • (1:Two (Res F d)) := by
    rw [div_eq_mul_inv,mul_comm c,map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rad,Matrix.smul_apply,smul_eq_mul]
  change word d u*rev x = rad (f _) (f _)*_
  rw [r,Matrix.smul_mul,one_mul,←smul_smul,←b,smul_smul,i,one_smul]

lemma endRel [Fintype F] {u v : List F} {a b c : F} (ha : a≠0) (hb : b≠0) (nv : v.prod≠0)
    (h : word d ([a]++u++v.reverse++[b])=embed F d c • rev (LUEnds.point F d)) :
    rel d u v (c/(b*v.prod)) (c/(a*v.prod)) := by
  let x := LUEnds.point F d
  let f := embed F d
  have k : gen x (f a)*word d u*(rev x*(word d v).adjugate*rev x)*gen x (f b)=f c • rev x := by
    unfold word at h
    rw [cat,cat,cat,backwards,prod,prod,mul_one,prod,prod,mul_one] at h
    exact h
  have e := removePair _ _ _ _ _ _ k
  rw [det_word] at e
  have i : f ((a*b*v.prod)⁻¹)*(f a*f b*f v.prod)=1 := by
    rw [←map_mul,←map_mul,←map_mul,inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) nv),map_one]
  have r : rad (f (c/(b*v.prod))) (f (c/(a*v.prod))) =
      (f ((a*b*v.prod)⁻¹)*f c) • rad (f a) (f b) := by
    have ea : c/(b*v.prod)=(a*b*v.prod)⁻¹*c*a := by field_simp
    have eb : c/(a*v.prod)=(a*b*v.prod)⁻¹*c*b := by field_simp
    rw [ea,eb,map_mul,map_mul,map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rad,Matrix.smul_apply,smul_eq_mul]
  change word d u*rev x = rad (f _) (f _)*_
  rw [r,Matrix.smul_mul,←smul_smul,←e,smul_smul,i,one_smul]

lemma takeLow {u v : List F} {r s : F} (h : rel d u v r s) (i : ℕ) (hi : i< d) :
    (prod X C u 1 0).coeff i = s*(prod X C v 1 0).coeff i := by
  have p : word d u 1 0 = embed F d s * word d v 1 0 := by
    have e := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at e
    simpa [rev,rad] using e
  let f : F[X] →+* Res F d := AdjoinRoot.mk _
  have g (w : List F) : f (prod X C w 1 0)=word d w 1 0 :=
    congrFun (congrFun (maps f w) 1) 0
  have q : X^d ∣ prod X C u 1 0-C s*prod X C v 1 0 := by
    rw [←AdjoinRoot.mk_eq_zero,map_sub,map_mul]
    change f _ - f _ * f _=0
    rw [g,g,p]
    exact sub_self _
  simpa only [coeff_sub,coeff_C_mul,sub_eq_zero] using (X_pow_dvd_iff.mp q i hi)

lemma near {w : List F} {n : ℕ} (len : w.length=n+1) {i : ℕ} (hi : n ≤ i+1) :
    (prod X C w 1 0).coeff i = if n=i then 1 else 0 := by
  have h := (top (w:=w) (by intro t;simp [t] at len)).2.2.2.2
  rw [len,Nat.add_sub_cancel] at h
  have q := h _ hi
  simpa only [coeff_sub,coeff_X_mul,coeff_X_pow,sub_eq_zero,show (i+1=n+1) ↔ n=i by omega] using q

lemma leading {w : List F} {n : ℕ} (len : w.length=n+1) :
    (prod X C w 1 0).coeff n = 1 := by simpa using near len (Nat.le_succ n)

lemma same {u v : List F} {r s : F} (h : rel d u v r s) (hu : u.length=d) (hv : v.length=d)
    (hd : 1≤ d) : s=1 := by
  obtain _|d := d
  · omega
  have e := takeLow h d (Nat.lt_succ_self _)
  rw [leading hu,leading hv,mul_one] at e
  exact e.symm

lemma scale (r : F) (h : r≠1) (a : F) (w : List F) {d : ℕ}
    (e : let A := prod X C (a::w)
         A 0 0 + (C r-1)*X^d - C r*X*A 1 0 - (C r-1)*A 1 1=0) :
    (prod X C (a/(1-r)::w)).trace=X^d := by
  have nz : (1-C r:F[X])≠0 := by rw [←map_one C,←map_sub]; exact C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
  have eq : (1-C r)*C (a/(1-r))=C a := by
    rw [←map_one C,←map_sub,←map_mul]
    congr 1
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))
  apply mul_left_cancel₀ nz
  simp only [prod,Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two] at e ⊢
  simp only [gen,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply] at e ⊢
  linear_combination e - (prod X C w) 1 0 * eq

lemma nonscalar (a : F) (ha : a≠0) (w : List F) (hw : 1 ≤ w.length) :
    prod X C (a::w) 0 0 ≠ X*prod X C (a::w) 1 0 := by
  have non : prod X C w 1 0≠0 := by
    intro e
    have t := leading (w:=w) (n:=w.length-1) (by omega)
    simp [e] at t
  simp only [prod,Matrix.mul_apply,Fin.sum_univ_two]
  simp [gen,non,ha]

lemma identify {u v : List F} {r s : F} (hd : 1≤ d) (hu : u.length=d) (hv : v.length=d)
    (e : rel d u v r s) :
    let A := prod X C u
    A 0 0+(C r-1)*X^d-C r*X*A 1 0-(C r-1)*A 1 1=0 := by
  have se := same e hu hv hd
  subst s
  let A := prod X C u
  let B := prod X C v
  let f : F[X] →+* Res F d := AdjoinRoot.mk _
  have nil : AdjoinRoot.mk ((X:F[X])^d) (X^d)=0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have mul {p : F[X]} {n : ℕ} (h : Low p n) : Low (C r*p) n :=
    (LUCover.mul_low (c:=0) (by simp) h).mono (by omega)
  have ta := top (w:=u) (by rintro rfl; simp at hu;omega)
  have tb := top (w:=v) (by rintro rfl; simp at hv;omega)
  simp only [hu,hv] at ta tb
  have he : rad (f (C r)) 1 * B.map f=A.map f*rev (f X) := by
    unfold A B
    rw [maps,maps]
    unfold rel at e
    rw [map_one] at e
    exact e.symm
  have rr (i j : Fin 2) := congrFun (congrFun he i) j
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at rr
  have r1 : C r*(B 0 0-X^d)=A 0 0-X^d := by
    apply inject (mul (tb.1.mono (Nat.sub_le d 1))) (ta.1.mono (Nat.sub_le d 1))
    simp only [map_mul,map_sub,nil,sub_zero]
    simpa [A,B,f,rad,rev] using rr 0 0
  have r2 : C r*B 0 1=0-X*(A 0 0-X^d)-A 0 1 := by
    apply inject (mul tb.2.1) (sub_low (sub_low (by simp [Low])
      ((LUCover.mul_low (natDegree_X (R:=F)).le ta.1).mono (show 1+(d-1)≤ d by omega))) ta.2.1)
    rw [map_mul,map_sub,map_sub,map_mul,map_sub,map_zero,nil,sub_zero]
    simpa [A,B,f,rad,rev,sub_eq_add_neg,mul_comm] using rr 0 1
  have r3 : B 1 0=A 1 0 := by
    apply inject tb.2.2.1 ta.2.2.1
    simpa [A,B,f,rad,rev] using rr 1 0
  have r4 : B 1 1=0-(X*A 1 0-X^d)-A 1 1 := by
    apply inject (tb.2.2.2.1.mono (Nat.sub_le d 1))
      ((sub_low (sub_low (by simp [Low]) ta.2.2.2.2) ta.2.2.2.1).mono (Nat.sub_le d 1))
    rw [map_sub,map_sub,map_sub,map_zero,map_mul,nil,sub_zero]
    simpa [A,B,f,rad,rev,sub_eq_add_neg,mul_comm] using rr 1 1
  have line : (X:F[X])^d*(A 0 0+(C r-1)*X^d-C r*X*A 1 0-(C r-1)*A 1 1)=C (r*v.prod+u.prod) := by
    rw [map_add,map_mul,←LUTight.determinant,←LUTight.determinant]
    change _ = C r*B.det+A.det
    rw [det_fin_two,det_fin_two,r3,r4]
    linear_combination -(0-(X*A 1 0-X^d)-A 1 1)*r1 + A 1 0*r2
  have k := congrArg (eval 0) line
  simp [zero_pow (show d≠0 by omega)] at k
  rw [←k,map_zero] at line
  exact (mul_eq_zero.mp line).resolve_left (pow_ne_zero _ X_ne_zero)

lemma split {w : List F} {j k : ℕ} (len : w.length=j+k) :
    ∃ u v : List F, u.length=j ∧ v.length=k ∧ w=u++v.reverse := by
  refine ⟨w.take j,(w.drop j).reverse,?_,?_,by simp⟩
  · rw [List.length_take,len];omega
  rw [List.length_reverse,List.length_drop,len];omega

lemma down {w : List F} {c : F} {i : ℕ} (hi : i≤ d)
    (e : word d w=embed F d c • rev (LUEnds.point F d)) :
    word i w=embed F i c • rev (LUEnds.point F i) := by
  have eq (k : ℕ) : word k w=embed F k c • rev (LUEnds.point F k) ↔
      (prod X C w).map (AdjoinRoot.mk (X^k)) =
      (C c • rev X).map (AdjoinRoot.mk ((X:F[X])^k)) := by
    rw [maps]
    have m : (C c • rev X).map (AdjoinRoot.mk ((X:F[X])^k)) =
        embed F k c • rev (LUEnds.point F k) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [rev,embed,LUEnds.point,Matrix.smul_apply,smul_eq_mul]
    rw [m];rfl
  rw [eq] at e ⊢
  ext a b
  exact AdjoinRoot.mk_eq_mk.mpr ((pow_dvd_pow X hi).trans
    (AdjoinRoot.mk_eq_mk.mp (congrFun (congrFun e a) b)))

lemma short [Fintype F] {w : List F} {c : F} (hd : 2≤ d) (nz : ∀ x ∈ w, x≠0)
    (e : word d w=embed F d c • rev (LUEnds.point F d)) : 2*d+2≤ w.length := by
  letI : Nontrivial (Res F d) := AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow];exact_mod_cast (by omega : d≠0))
  by_contra! bad
  by_cases small : w.length≤1
  · match w with
    | [] =>
      have h := congrFun (congrFun e 0) 1
      have k := congrFun (congrFun e 0) 0
      simp [rev,word,prod,Matrix.smul_apply,smul_eq_mul] at h k
      rw [←k] at h
      have ne : LUEnds.point F d ≠ 0 := by
        intro z
        have dv := AdjoinRoot.mk_eq_zero.mp z
        have u := degree_le_of_dvd dv X_ne_zero
        rw [degree_X,degree_X_pow] at u
        have : d≤1 := by exact_mod_cast u
        omega
      simp [ne] at h
    | [a] =>
      have h := congrFun (congrFun e 1) 0
      simp [word,prod,gen,rev] at h
    | a::b::t => simp at small
  let k := w.length/2-1
  let j := w.length-(k+1)
  have ik : k< d := by unfold k;omega
  have sh : j=k+1 ∨ j=k+2 := by unfold j k;omega
  obtain ⟨u,v,hu,hv,rfl⟩ := split (w:=w) (j:=k+1) (k:=j) (by unfold j k;omega)
  have nv : v.prod≠0 := List.prod_ne_zero (fun h => nz 0 (by simp [h]) rfl)
  have t := plainRel nv e
  have line := takeLow t k ik
  rw [leading hu] at line
  rcases sh with hj | hj
  · have h := identify (d:=k+1) (u:=u) (v:=v) (r:=c/v.prod) (s:=c/v.prod)
        (by omega) hu (hv.trans hj) (plainRel nv (down ik e))
    rw [leading (hv.trans hj),mul_one] at line
    rw [←line,map_one] at h
    simp only [sub_self,zero_mul,add_zero,one_mul,sub_zero,sub_eq_zero] at h
    obtain _|⟨a,l⟩ := u
    · simp at hu
    cases l with
    | nil =>
      have hv1 : v.length=1 := by simp at hu;omega
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hv1
      have eq := congrFun (congrFun e 1) 0
      simp [word,prod,rev,gen,Matrix.mul_apply,Fin.sum_univ_two] at eq
      have dv := AdjoinRoot.mk_eq_zero.mp eq
      have u := degree_le_of_dvd dv X_ne_zero
      rw [degree_X,degree_X_pow] at u
      have : d≤1 := by exact_mod_cast u
      omega
    | cons b l => exact nonscalar a (nz _ (by simp)) (b::l) (by simp) h
  · rw [near (i:=k) (hv.trans hj) le_rfl,if_neg (by omega),mul_zero] at line
    exact one_ne_zero line
end
end LUMinimal

open LUPhase LUEnds in
theorem lu_reflection_minimum {F : Type} [Field F] [Fintype F] {d : ℕ} (hd : 2≤d)
    {w : List F} {c : F} (nz : ∀ x ∈ w, x≠0)
    (e : word d w=embed F d c • rev (LUEnds.point F d)) :
    2*d+2≤w.length := LUMinimal.short hd nz e
