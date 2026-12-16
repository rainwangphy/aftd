import AFTD.Prelude
import AFTD.Kb.Tcs.LuCentralBridgeReversal
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.G

/-!
# lu_power_split_pair

Topic: graphs   Node: 16e8e8726e0a

Provenance: helper lemma. Campaign OP-3475, arXiv:2612.15984, Conjecture 1. The two fractions in lu_girth_central_bridge_iff. Experiments 63698, 63708, 63714, 63716.

Let F be a field and suppose t in F is different from the images of all natural numbers between zero and j inclusive. For every positive d at most 2^j+1 there is a polynomial P with constant coefficient one for which both X^d and X^(d−1) have all splits successful at P, in the sense of LUGap.splitTest. This works at every d for nonprime finite fields.
-/

set_option maxHeartbeats 3000000
namespace LUNil
open Polynomial LUGap LUHeads LUGlue LUCurve LUPivotNorm LUCount

variable {F : Type} [Field F] {P T : F[X]} {d h k j : ℕ} {c : F}

def good (d : ℕ) (P : F[X]) : Prop := splitTest (X^d) P d ∧ splitTest (X^(d-1)) P (d-1)

lemma pass (hd : 1≤d) (l : (j+1)/2≤d) (l' : j/2≤d-1) (u : good d P) : history j (X^d) P := by
  refine ⟨⟨l.trans u.1.1, fun a b e v => u.1.2 a b e (v.trans l)⟩,?_⟩
  rw [show (X:F[X])^d=X*X^(d-1) by rw [←pow_succ',Nat.sub_add_cancel hd],
    cancelX (pow_ne_zero _ X_ne_zero) (by rw [natDegree_X_pow];omega)]
  exact ⟨l'.trans u.2.1, fun a b e v => u.2.2 a b e (v.trans l')⟩

lemma halves (hd : 1 ≤ d) (unit : c≠0) (dv : X^d ∣ P*T-C c)
    (u : history (d-1) (X^d) P) (v : history (d-1) (X^d) T) : good d P := by
  have dn := pow_ne_zero d (X_ne_zero (R:=F))
  have l : (X^d:F[X]).natDegree=d := natDegree_X_pow _
  have l' : (X^(d-1):F[X]).natDegree=d-1 := natDegree_X_pow _
  constructor
  · have a := (lu_split_reversal unit dv (r:=(d-1+1)/2) (s:=(d-1+1)/2)
      (by omega) (by omega) (by omega)).mpr ⟨u.1,v.1⟩
    rwa [l] at a
  have dv' : X^(d-1) ∣ P*T-C c := dvd_trans (pow_dvd_pow X (by omega : d-1≤d)) dv
  have smaller (Y : F[X]) (a : history (d-1) (X^d) Y) :
      splitTest (X^(d-1)) Y ((d-1)/2) := by
    rw [←cancelX (pow_ne_zero _ X_ne_zero) (by omega),←pow_succ',Nat.sub_add_cancel hd]
    exact a.2
  have a := (lu_split_reversal unit dv' (r:=(d-1)/2) (s:=(d-1)/2)
    (by omega) (by omega) (by omega)).mpr ⟨smaller _ u,smaller _ v⟩
  rwa [l'] at a

lemma lift_prefix (j e : ℕ) (he : 1 ≤ e) (l : (j+1)/2 ≤ e) (v : j/2 ≤ e-1)
    (m : d=k+e) (len : j+1=d) (h : good e P) (c : F) :
    history j (X^d) (C c+X^k*P) := by
  have dg (i : ℕ) : ((X:F[X])^i).degree=↑i := degree_X_pow _
  apply (same_history (dg d) (dg e) (by omega) l _).mpr (pass he l v h)
  rw [m,show (X:F[X])^e*(C c+X^k*P)-P*X^(k+e)=X^e*C c by rw [pow_add];ring]
  apply low_of_deg
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X_pow,natDegree_C]
  omega

lemma even (hh : 1 ≤ h) (a : good h P) (hc : c ≠ 0) : good (h+h) (C c+X^h*P) := by
  apply halves (T:=C (-c)+X^h*P) (by omega) (neg_ne_zero.mpr (mul_ne_zero hc hc))
  · refine ⟨P^2,?_⟩
    rw [map_neg,map_neg,map_mul,pow_add]
    ring
  · exact lift_prefix _ h hh (by omega) (by omega) rfl (by omega) a _
  exact lift_prefix _ h hh (by omega) (by omega) rfl (by omega) a _

lemma odd (hh : 1 ≤ h) (a : good (h+1) P) (b : good (h+1) (P-X^h*C (1:F)))
    (p : P.coeff 0=1) : good (h+h+1) (1+X^h*P) := by
  let T := P-X^h*C (1:F)
  apply halves (T:=C (-1)+X^h*T) (by omega) (neg_ne_zero.mpr one_ne_zero)
  · have t : T.coeff 0=1 := by simp [T,coeff_sub,p,coeff_X_pow_mul',show 0≠h by omega]
    have dv : X ∣ P*T-1 := by
      rw [X_dvd_iff]
      simp [p,t]
    obtain ⟨R,r⟩ := dv
    refine ⟨R,?_⟩
    rw [map_neg,map_one,pow_succ,pow_add,mul_assoc,←r]
    unfold T
    rw [map_one]
    ring
  · simpa only [map_one] using
      (lift_prefix (d:=h+h+1) (k:=h) (h+h+1-1) (h+1) (by omega) (by omega)
        (by omega) (by omega) (by omega) a (1:F))
  exact lift_prefix _ (h+1) (by omega) (by omega) (by omega) (by omega) (by omega) b _
end LUNil

namespace LUNil
open Polynomial LUCurve LUCount LUGap LUHeads LUGlue LUPivotNorm
variable {F : Type} [Field F] {h : ℕ} {P : F[X]}

lemma bigX (h : ℕ) : subst2 0 (X^h:F[X]) = X^(h+h) := by
  rw [subst2,pow_zero,one_mul,map_pow,expand_X,←pow_mul,show 2*h=h+h by omega]

lemma separate (h : ℕ) (a b i j P : F[X]) (t : F)
    (dv : X^(h+1+(h+1)) ∣
      (subst2 0 a + subst2 1 b) - (subst2 0 P + X^(h+1+h)*C t)*(subst2 0 i+subst2 1 j)) :
    X^(h+1) ∣ a-P*i ∧ X^(h+1) ∣ b-P*j-X^h*C t*i := by
  let D : F[X] := X^(h+1)
  have e : subst2 0 D ∣ subst2 1 (b-P*j-X^h*C t*i)+subst2 0 (a-P*i) := by
    unfold D
    rw [bigX]
    convert dvd_add dv (dvd_mul_right (X^(h+1+(h+1))) (C t*expand F 2 j)) using 1
    simp only [subst2,pow_zero,one_mul,pow_one,map_sub,map_mul,map_pow,expand_C,expand_X]
    ring
  have hh := (LUParity.divide (show 1+0=1 from rfl)).mp e
  rw [pow_zero,one_mul] at hh
  exact hh.symm

lemma zeroX (a : ℕ) (p : F[X]) (l : Low (X*p) (a+1)) : Low p a := by
  intro i hi
  have t := l (i+1) (by omega)
  rwa [coeff_X_mul] at t

lemma vary (h : ℕ) (t : F) (ht : t≠0) (u : good (h+1) P) :
    good (h+1+(h+1)) (subst2 0 P+X^(h+1+h)*C t) := by
  have hg : splitTest (X^h) P h := u.2
  have hl : splitTest (X^(h+1)) P (h+1) := u.1
  have a0 := natDegree_X_pow (R:=F) h
  have a1 := natDegree_X_pow (R:=F) (h+1)
  constructor
  · refine ⟨by rw [natDegree_X_pow],?_⟩
    intro a b ab le f g hf hG dv
    rw [natDegree_X_pow] at ab
    obtain ⟨A,B,fa,la,lb⟩ := LUParity.two f a hf
    obtain ⟨I,J,gi,li,lj⟩ := LUParity.two g b hG
    rw [fa,gi] at dv
    obtain ⟨d,e⟩ := separate h A B I J P t dv
    have down : X^h ∣ B-P*J := by
      convert dvd_add (dvd_trans (pow_dvd_pow X (by omega : h≤h+1)) e)
        (dvd_mul_of_dvd_left (dvd_mul_right (X^h) (C t)) I) using 1; ring
    have all : A=0 ∧ B=0 ∧ I=0 ∧ J=0 := by
      by_cases par : b%2=0
      · obtain ⟨aa,ii⟩ := hl.2 _ _ (by omega : (a+1)/2+(b+1)/2=(X^(h+1):F[X]).natDegree)
          (by omega) A I la li d
        rw [ii,mul_zero,sub_zero] at e
        obtain ⟨bb,jj⟩ := hl.2 (a/2) (b/2) (by omega) (by omega) B J lb lj e
        exact ⟨aa,bb,ii,jj⟩
      obtain ⟨bb,jj⟩ := hg.2 (a/2) (b/2) (by omega) (by omega) B J lb lj down
      rw [bb,jj,mul_zero,sub_zero,zero_sub,dvd_neg,pow_succ,mul_assoc] at e
      have xi : X ∣ I := by
        have dd : X ∣ C t*I := (mul_dvd_mul_iff_left
          (pow_ne_zero h (X_ne_zero (R:=F)))).mp e
        obtain ⟨L,l⟩ := dd
        exact ⟨C t⁻¹*L,by
          rw [mul_left_comm,←l,←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]⟩
      obtain ⟨I',hi⟩ := xi
      have xa : X ∣ A := by
        have hh : X ∣ A-P*I := dvd_trans (dvd_pow_self _ (by omega : h+1≠0)) d
        simpa using dvd_add hh (dvd_mul_of_dvd_right (show X ∣ I from ⟨I',hi⟩) P)
      obtain ⟨A',ha⟩ := xa
      rw [ha] at la
      rw [hi] at li
      have da : X^h ∣ A'-P*I' := by
        rw [ha,hi,pow_succ',mul_left_comm P,←mul_sub] at d
        exact (mul_dvd_mul_iff_left X_ne_zero).mp d
      obtain ⟨aa,ii⟩ := hg.2 (a/2) (b/2) (by omega) (by omega) A' I'
        (zeroX _ _ (la.mono (by omega))) (zeroX _ _ (li.mono (by omega))) da
      exact ⟨by simp [ha,aa],bb,by simp [hi,ii],jj⟩
    obtain ⟨aa,bb,ii,jj⟩ := all
    simp [fa,gi,aa,bb,ii,jj,subst2]
  rw [show h+1+(h+1)-1=h+1+h by omega]
  have w : subst2 1 (X^h:F[X]) = X^(h+1+h) := by
    rw [subst2,pow_one,map_pow,expand_X,←pow_mul,←pow_succ',show 2*h+1=h+1+h by omega]
  have q := (lu_parity_split_iff (show 0+1=1 from rfl) (Y:=P)
    (r:=h+1+h) (pow_ne_zero h (X_ne_zero (R:=F)))).mpr (by
      rw [pow_one,pow_zero,one_mul,←pow_succ',show (h+1+h+1)/2=h+1 by omega,
        show (h+1+h)/2=h by omega]
      exact ⟨hl,hg⟩)
  rw [w] at q
  refine ⟨q.1,?_⟩
  intro a b ab le f g hf hG dv
  exact q.2 _ _ ab le f g hf hG (by
    convert dvd_add dv (dvd_mul_right (X^(h+1+h)) (C t*g)) using 1
    ring)

end LUNil

namespace LUNil
open Polynomial LUCurve LUCount LUGap LUHeads LUGlue LUPivotNorm
variable {F : Type} [Field F] {h d : ℕ}

lemma zero_split (D P : F[X]) (dn : D≠0) : splitTest D P 0 := by
  refine ⟨by omega,?_⟩
  intro a b e u f g hf hg dv
  have z : g=0 := by ext i;simpa using hg i (by omega)
  rw [z,mul_zero,sub_zero] at dv
  exact ⟨from_low (hf.mono (show a≤D.natDegree by omega)) (degree_eq_natDegree dn) dv,z⟩

lemma seed : good 1 (1:F[X]) := by
  refine ⟨?_,zero_split _ _ (pow_ne_zero _ X_ne_zero)⟩
  have h := lu_split_reversal (B:=(X:F[X])^1) (P:=1) (Q:=1) (K:=(1:F)) one_ne_zero
    (by simp) (r:=0) (s:=0) (by omega) (by omega) (by simp)
  rw [show (1:ℕ)=(X^1:F[X]).natDegree by simp]
  simp only [natDegree_X_pow] at *
  exact h.mpr ⟨zero_split _ _ (pow_ne_zero _ X_ne_zero),zero_split _ _ (pow_ne_zero _ X_ne_zero)⟩

def family (F : Type) [Field F] (d i : ℕ) : Prop :=
  ∃ P : F[X], P.coeff 0=1 ∧
    ∀ t : F, (∀ j : ℕ, j ≤ i → t ≠ (j:F)) → good d (P+X^(d-1)*C t)

lemma restart (h : ℕ) (u : ∃ P : F[X], good (h+1) P ∧ P.coeff 0=1) :
    family F (h+1+(h+1)) 0 := by
  obtain ⟨P,a,b⟩ := u
  refine ⟨subst2 0 P,?_,?_⟩
  · simp [subst2,coeff_expand (by decide : 0<2),b]
  intro t ht
  have z : t ≠ 0 := by simpa using ht 0 le_rfl
  rw [show h+1+(h+1)-1=h+1+h by omega]
  exact vary h t z a

lemma grow (h i : ℕ) (hh : 1≤h) (a : family F (h+1) i) :
    family F (h+h+1) (i+1) := by
  obtain ⟨P,hp,u⟩ := a
  refine ⟨1+X^h*P,by rw [coeff_add,coeff_one_zero,coeff_X_pow_mul',if_neg (by omega),add_zero],?_⟩
  intro t ht
  have e := u t (fun j hj => ht j (by omega))
  have f := u (t-1) (by
    intro j hj eq
    apply ht (j+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one,←eq];ring)
  rw [Nat.add_sub_cancel] at e f
  have w := LUNil.odd hh e (by rw [map_sub,mul_sub,←add_sub_assoc] at f;exact f) (by
    rw [coeff_add,coeff_X_pow_mul',if_neg (by omega),add_zero,hp])
  rw [Nat.add_sub_cancel,pow_add,show (1:F[X])+X^h*P+X^h*X^h*C t=1+X^h*(P+X^h*C t) by ring]
  exact w

lemma realize {j : ℕ} (hd : 2≤d) (a : family F d j) (t : F)
    (ht : ∀ l : ℕ, l≤j → t ≠ (l:F)) : ∃ P : F[X], good d P ∧ P.coeff 0=1 := by
  obtain ⟨P,hp,u⟩ := a
  exact ⟨_,u t ht,by rw [coeff_add,coeff_X_pow_mul',if_neg (by omega),add_zero,hp]⟩

lemma tree (t : F) (j : ℕ) (ht : ∀ l : ℕ, l≤j → t ≠ (l:F))
    (d : ℕ) (hd : 2≤d) (h : d ≤ 2^j+1) : ∃ i ≤ j, family F d i := by
  induction j generalizing d with
  | zero =>
    rw [pow_zero] at h
    have : d=2 := by omega
    subst d
    exact ⟨0,le_rfl,restart 0 ⟨1,seed,coeff_one_zero⟩⟩
  | succ j ih =>
    rw [pow_succ] at h
    have h' : ∀ l : ℕ, l ≤ j → t ≠ (l:F) := fun l hl => ht l (by omega)
    by_cases e : d%2=0
    · obtain ⟨u,eq⟩ : ∃ u, d=u+1+(u+1) := ⟨d/2-1,by omega⟩
      refine ⟨0,Nat.zero_le _,eq.symm ▸ restart u ?_⟩
      by_cases z : u=0
      · subst u;exact ⟨1,seed,coeff_one_zero⟩
      obtain ⟨l,hl,f⟩ := ih h' (u+1) (by omega) (by omega)
      exact realize (by omega) f t (fun x hx => h' x (hx.trans hl))
    let u := d/2
    have eq : d=u+u+1 := by unfold u;omega
    have hu : 1≤u := by omega
    obtain ⟨l,hl,f⟩ := ih h' (u+1) (by omega) (by omega)
    exact ⟨l+1,by omega,eq.symm ▸ grow u l hu f⟩

end LUNil

open Polynomial LUGap LUNil in
theorem lu_power_split_pair {F : Type} [Field F] (j : ℕ) (t : F)
    (ht : ∀ i : ℕ, i ≤ j → t ≠ (i:F)) (d : ℕ) (hd : 1 ≤ d) (lim : d ≤ 2^j+1) :
    ∃ P : F[X], P.coeff 0 = 1 ∧ splitTest (X^d) P d ∧ splitTest (X^(d-1)) P (d-1) := by
  by_cases d1 : d=1
  · subst d; exact ⟨1,coeff_one_zero,seed⟩
  obtain ⟨i,hi,a⟩ := tree t j ht d (by omega) lim
  obtain ⟨P,u,v⟩ := realize (by omega) a t (fun l hl => ht l (hl.trans hi))
  exact ⟨P,v,u⟩
