import AFTD.Prelude
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuQuadraticSieveData

/-!
# lu_pivot_norm_cofactor_test

Topic: graphs   Node: ba3195cfe853

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Odd half-lengths, testing primes through the complementary divisor of the norm. Experiment 62999.

For n=2m+1 odd, K nonzero, r=2k+s≤m−2, take monic g of degree k, deg f<m−k, W=X^s g, V=X^(1−s) f. Factor X^(m+1)fg−X^(1−s)f²−K X^s g²=QD with Q monic prime of degree m. A reduced U=f/W mod Q passes all r tests in both directions precisely when f is nonzero of degree at least ⌈r/2⌉, W and V are coprime and D=AV+BW gives r successful tests on both A/W and B/V. Moreover the degree-m coefficient of D equals f_{m−k−1}. Thus one can test both histories and the next loss from the complementary divisor.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

namespace LUPivotNorm
open Polynomial LUCount LUPoly LUCurve LUHeads LUGap
variable {F : Type} [Field F] {Q D f g W A U V B : F[X]} {K : F} {m r j k : ℕ}

lemma numerator_unit (w : W≠0) (d : W.natDegree=j) (h : splitTest W A j) :
    IsCoprime W A := by
  apply isRelPrime_iff_isCoprime.mp
  intro C hc ha
  obtain ⟨p,e⟩ := hc
  obtain ⟨q,t⟩ := ha
  have nz := mul_ne_zero_iff.mp (show C*p≠0 by rwa [←e])
  by_cases z : C.natDegree=0
  · have cu := eq_C_of_natDegree_eq_zero z
    have n : C.coeff 0 ≠ 0 := fun he => nz.1 (cu.trans (by rw [he,map_zero]))
    rw [cu]
    exact (isUnit_iff_ne_zero.mpr n).map Polynomial.C
  have low : Low p j := by
    rw [e,natDegree_mul nz.1 nz.2] at d
    exact low_of_deg (by omega)
  exact False.elim (nz.2 (h.2 0 j (by omega) le_rfl 0 p
    (by intro i hi;simp) low ⟨-q,by rw [e,t];ring⟩).2)

lemma parity_other (h : history r W A) :
    splitTest W (X^(1-r%2)*A) ((r+1)/2) := by
  rcases (show r%2=0 ∨ r%2=1 by omega) with t|t
  · rw [t,show (1:ℕ)-0=1 by omega,pow_one,show (r+1)/2=r/2 by omega]
    exact h.2
  · rw [t,Nat.sub_self,pow_zero,one_mul]
    exact h.1

lemma top_eq (q : Q.Monic) (qd : Q.natDegree=m) (hg : g.Monic) (gd : g.natDegree=k)
    (hr : 2*k+2≤ m) (s : ℕ) (hs : s≤1) (hf : Low f (m-k))
    (e : Q*D=X^(m+1)*f*g-X^(1-s)*f^2-C K*X^s*g^2) :
    D.coeff m=f.coeff (m-k-1) := by
  have df : f.natDegree≤ m-k-1 := by
    by_cases h : f=0
    · simp [h]
    have := hf.deg h
    omega
  have up : (X^(m+1)*f*g).natDegree≤ m+m := by
    have a := natDegree_mul_le (p:=X^(m+1)) (q:=f)
    rw [natDegree_X_pow] at a
    apply natDegree_mul_le.trans
    omega
  have t : (X^(1-s)*f^2).natDegree< m+m := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow,natDegree_pow]
    omega
  have l : (C K*X^s*g^2).natDegree< m+m := by
    apply natDegree_mul_le.trans_lt
    have a := natDegree_mul_le (p:=C K) (q:=X^s)
    rw [natDegree_C,natDegree_X_pow] at a
    rw [natDegree_pow]
    omega
  have dd : D.natDegree≤ m := by
    by_cases z : D=0
    · simp [z]
    have hh : (Q*D).natDegree≤ m+m := by
      rw [e]
      exact (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le up t.le)) l.le)
    rw [natDegree_mul q.ne_zero z] at hh
    omega
  have h := congrArg (fun P : F[X] => P.coeff (m+m)) e
  rw [coeff_mul_add_eq_of_natDegree_le qd.le dd,←qd, q.coeff_natDegree,qd,one_mul,
    coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt t,coeff_eq_zero_of_natDegree_lt l,
    sub_zero,sub_zero,mul_assoc,coeff_X_pow_mul',if_pos (by omega : m+1≤ m+m),
    show m+m-(m+1)=m-k-1+k by omega,coeff_mul_add_eq_of_natDegree_le df gd.le,
    ←gd,hg.coeff_natDegree,gd,mul_one] at h
  exact h

lemma same_mod (W B J : F[X]) :
    history r W B ↔ history r W (B+W*J) := by
  -- Only strictly negative powers matter.
  constructor
  · rintro ⟨a,b⟩
    refine ⟨⟨a.1,?_⟩,⟨b.1,?_⟩⟩
    · intro u v e le f g hf hg d
      exact a.2 u v e le f g hf hg (by convert dvd_add d (dvd_mul_right W (J*g)) using 1; ring)
    · intro u v e le f g hf hg d
      exact b.2 u v e le f g hf hg (by convert dvd_add d (dvd_mul_right W (X*J*g)) using 1; ring)
  · rintro ⟨a,b⟩
    refine ⟨⟨a.1,?_⟩,⟨b.1,?_⟩⟩
    · intro u v e le f g hf hg d
      exact a.2 u v e le f g hf hg (by convert dvd_sub d (dvd_mul_right W (J*g)) using 1; ring)
    · intro u v e le f g hf hg d
      exact b.2 u v e le f g hf hg (by convert dvd_sub d (dvd_mul_right W (X*J*g)) using 1; ring)

end LUPivotNorm

open Polynomial LUCurve LUGap LUCount in
theorem lu_pivot_norm_cofactor_test {F : Type} [Field F] [Fintype F]
    {m r : ℕ} (hm : 2≤ m) (hr : r≤ m-2)
    {K : F} (hk : K≠0) {Q D g f : F[X]}
    (hq : Q ∈ primes F m) (hg : g.Monic) (gd : g.natDegree=r/2)
    (hf : Low f (m-r/2))
    (factor : Q*D=X^(m+1)*f*g-X^(1-r%2)*f^2-C K*X^(r%2)*g^2) :
    let W := X^(r%2)*g
    let V := X^(1-r%2)*f
    let ok := fun (B P : F[X]) =>
      splitTest B P ((r+1)/2) ∧ splitTest B (X*P) (r/2)
    ((∃ U : F[X], Low U m ∧ Q ∣ f-W*U ∧ ok Q U ∧ ok Q (X^m-U)) ↔
      ((r+1)/2 ≤ f.natDegree ∧ f≠0 ∧ IsCoprime W V ∧
        ∃ A B : F[X], D=A*V+B*W ∧ ok W A ∧ ok V B)) ∧
      D.coeff m = f.coeff (m-r/2-1) := by
  let W := X^(r%2)*g
  let V := X^(1-r%2)*f
  obtain ⟨q,_,qd⟩ := mem_primes.mp hq
  have qd' : Q.degree=↑m := (degree_eq_natDegree q.ne_zero).trans (by rw [qd])
  have w : W≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hg.ne_zero
  have wd : W.natDegree=(r+1)/2 := by
    rw [show W=X^(r%2)*g from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) hg.ne_zero,
      natDegree_X_pow,gd]
    omega
  have wd' : W.degree=↑((r+1)/2) := (degree_eq_natDegree w).trans (by rw [wd])
  have c : IsCoprime W Q := LUFlag.coprime hq hm hg.ne_zero (by omega) (r%2)
  have ff : Q*D=X^m*V*W-V*f-C K*g*W := by
    rw [factor,pow_succ]
    unfold V W
    rcases (show r%2=0 ∨ r%2=1 by omega) with z|z <;> rw [z] <;> simp <;> ring
  have left (U A : F[X]) (ha : W*U-f=Q*A) :
      LUPivotNorm.history r Q U ↔ LUPivotNorm.history r W A := by
    apply LUPivotNorm.same_history qd' wd' (by omega) le_rfl
    rw [show W*U-A*Q=f by linear_combination ha,show m+(r+1)/2-r=m-r/2 by omega]
    exact hf
  have right (h : (r+1)/2≤f.natDegree) (nz : f≠0) (U B : F[X])
      (hb : V*(X^m-U)-C K*g=Q*B) :
      LUPivotNorm.history r Q (X^m-U) ↔ LUPivotNorm.history r V B := by
    have vd : V.natDegree=1-r%2+f.natDegree := by
      rw [show V=X^(1-r%2)*f from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) nz,
        natDegree_X_pow]
    have v0 : V≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz
    apply LUPivotNorm.same_history qd' (degree_eq_natDegree v0) (by omega) (by omega)
    rw [show V*(X^m-U)-B*Q=C K*g by linear_combination hb]
    apply LUCurve.low_of_deg
    apply natDegree_mul_le.trans_lt
    rw [natDegree_C]
    omega
  refine ⟨?_,LUPivotNorm.top_eq q qd hg gd (by omega) _ (by omega) hf factor⟩
  constructor
  · rintro ⟨U,hU,d,a,b⟩
    change LUPivotNorm.history r Q U at a
    change LUPivotNorm.history r Q (X^m-U) at b
    obtain ⟨A,ha⟩ := (dvd_neg.mpr d)
    have eq : W*U-f=Q*A := by rw [←ha];unfold W;ring
    have dv : Q ∣ W*(V*(X^m-U)-C K*g) :=
      ⟨D-A*V,by linear_combination -ff - V*eq⟩
    obtain ⟨B,eb⟩ := c.symm.dvd_of_dvd_mul_left dv
    have de : D=A*V+B*W := by
      apply mul_left_cancel₀ q.ne_zero
      linear_combination ff + V*eq + W*eb
    have large : ¬Low f ((r+1)/2) := by
      intro h
      have l : Q ∣ C K*g-X^(1-r%2)*(X^m-U)*f :=
        ⟨-B,by unfold V at eb;linear_combination -eb⟩
      have lo : Low (C K*g) (m-(r+1)/2) := by
        apply LUCurve.low_of_deg
        apply natDegree_mul_le.trans_lt
        rw [natDegree_C];omega
      have z := (LUPivotNorm.parity_other b).2 _ _ (by omega : m-(r+1)/2+(r+1)/2=Q.natDegree)
        le_rfl _ _ lo h l
      exact mul_ne_zero (C_ne_zero.mpr hk) hg.ne_zero z.1
    have nz : f≠0 := by intro z;apply large;intro i hi;rw [z,coeff_zero]
    have h : (r+1)/2≤f.natDegree := le_of_not_gt fun u => large (LUCurve.low_of_deg u)
    have aa := (left U A eq).mp a
    have co := c.mul_right (LUPivotNorm.numerator_unit w wd (LUPivotNorm.parity_other aa))
    have cop : IsCoprime W V := by
      rw [←isRelPrime_iff_isCoprime] at co ⊢
      intro p pw pv
      apply co pw
      have eq' : Q*(X^(1-r%2)*A)=W*(X^(1-r%2)*U)-V := by
        unfold V
        linear_combination -X^(1-r%2)*eq
      rw [eq']
      exact dvd_sub (dvd_mul_of_dvd_left pw _) pv
    exact ⟨h,nz,cop,A,B,de,aa,(right h nz U B eb).mp b⟩
  · rintro ⟨h,nz,co,A,B,de,aa,bb⟩
    change IsCoprime W V at co
    change D=A*V+B*W at de
    change LUPivotNorm.history r W A at aa
    change LUPivotNorm.history r V B at bb
    have e : V*(Q*A+f)=W*(X^m*V-C K*g-Q*B) := by
      linear_combination ff - Q*de
    obtain ⟨U,eu⟩ := co.dvd_of_dvd_mul_left (show W ∣ V*(Q*A+f) from ⟨_,e⟩)
    have ha : W*U-f=Q*A := by linear_combination -eu
    have hb : V*(X^m-U)-C K*g=Q*B := by
      apply mul_left_cancel₀ w
      linear_combination -e + V*eu
    obtain ⟨J,ej⟩ := LUPoly.rem U Q
    have sz : Low (U%Q) m := (degree_lt_iff_coeff_zero ..).mp
      ((degree_mod_lt U q.ne_zero).trans_eq qd')
    have t : W*(U%Q)-f=Q*(A+W*(-J)) := by linear_combination ha - W*ej
    have p : V*(X^m-U%Q)-C K*g=Q*(B+V*J) := by linear_combination hb + V*ej
    exact ⟨U%Q,sz,⟨-(A+W*(-J)),by change f-W*(U%Q)=_;linear_combination -t⟩,
      (left _ _ t).mpr ((LUPivotNorm.same_mod W A (-J)).mp aa),
      (right h nz _ _ p).mpr ((LUPivotNorm.same_mod V B J).mp bb)⟩
