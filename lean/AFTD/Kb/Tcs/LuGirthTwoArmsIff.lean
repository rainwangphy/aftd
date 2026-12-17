import AFTD.Prelude
import AFTD.Kb.Tcs.LuBridgeCompletionTest
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuPooledPrefixBalance

/-!
# lu_girth_two_arms_iff

Topic: graphs   Node: 3dd47d1f23cc

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Separating the two local histories by complementary cuts. Experiment 64996 motivated the use of both ends.

Let q be odd, k,j arbitrary nonnegative, m=k+1+j+1 and n=2m+1. Girth 2n for Lambda(2n−4,q) is equivalent to LUJoined.fits F k j. This condition also gives girth 2n for Lambda(2n−5,q). Independently take two arms. At k choose g=X^k+p monic with p below k and A,E below k+1, with XgR=1+AE and the 2k+1 initial history tests on A/(Xg) passing. At j choose h=X^j+t, B,H,T by the same rule. Take nonzero y,z,c and put S=Xg+yE, V=Xh+zH. The only coupling is X^m=SV+(A+yR)V+(B+zT)S+c(Xgh+hA+gB). It is affine in y,z,yz,c. Neither side has to know a common global modulus in advance.
-/

namespace LUJoined
open Polynomial LUCurve LUPivotNorm

def arm {F : Type} [Field F] (k : ℕ) (p A E R : F[X]) : Prop :=
  Low p k ∧ Low A (k+1) ∧ Low E (k+1) ∧ X*(X^k+p)*R = 1+A*E ∧
    history (2*k+1) (X*(X^k+p)) A

def fits (F : Type) [Field F] (k j : ℕ) : Prop :=
  ∃ (p A E R t B H T : F[X]) (y z c : F),
    arm k p A E R ∧ arm j t B H T ∧ y≠0 ∧ z≠0 ∧ c≠0 ∧
    let g := X^k+p
    let h := X^j+t
    let S := X*g + C y*E
    let V := X*h + C z*H
    X^(k+1+(j+1)) = S*V + (A+C y*R)*V + (B+C z*T)*S +
      C c*(X*g*h+h*A+g*B)
end LUJoined
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
namespace LUJoined
open Polynomial LUPivotNorm LUHeads LUGlue LUCover LUCurve LUGap
variable {F : Type} [Field F] {k j m : ℕ}
  {p t A B E H R T U V Q g h f w : F[X]} {K y z c : F}

lemma window (hp : Low p k) (he : Low E (k+1)) (y : F) :
    (X*(X^k+p)+C y*E).Monic ∧ (X*(X^k+p)+C y*E).natDegree=k+1 := by
  rw [mul_add,←pow_succ',add_assoc]
  apply mon
  apply add_low
  · exact (mul_low natDegree_X.le hp).mono (by omega)
  exact (mul_low (natDegree_C y).le he).mono (by omega)

lemma markLow {d : ℕ} (mm : f.Monic) (dd : f.natDegree=d) (hy : y≠0) :
    Low (C y*f) (d+1) ∧ (C y*f).coeff d ≠ 0 := by
  constructor
  · apply low_of_deg
    rw [natDegree_mul (C_ne_zero.mpr hy) mm.ne_zero,natDegree_C,dd]
    omega
  rw [coeff_C_mul,←dd,coeff_natDegree,mm.leadingCoeff,mul_one]
  exact hy

lemma front [Fintype F] (a : arm k p A E R) (b : arm j t B H T) (hy : y≠0)
    (l : Q.degree=↑(k+1+(j+1))) (eq : X*(X^k+p)*U-C y*(X*(X^j+t)+C z*H)=Q*A) :
    history (2*(k+1)) Q U := by
  obtain ⟨mon,deg⟩ := window b.1 b.2.2.1 z
  obtain ⟨low,top⟩ := markLow mon deg hy
  rw [show 2*(k+1)=2*k+2 by omega]
  exact middle l rfl a.1 low top eq a.2.2.2.2

lemma put [Fintype F] (hk : K≠0) (qd : Q.natDegree=m) (qn : Q≠0)
    (len : k+1+(j+1)=m) (root : Q ∣ X*U*V-C K) (sum : X^m=Q+U+V)
    (a : history (2*(k+1)) Q U) (b : history (2*(j+1)) Q V) :
    Q ∣ X*U*(X^m-U)-C K ∧ prior m (m-1) Q U := by
  have rel : X^m-U=V+Q*1 := by rw [sum];ring
  have r : Q ∣ X*U*(X^m-U)-C K := by
    obtain ⟨J,e⟩ := root
    exact ⟨J+X*U,by rw [rel];linear_combination e⟩
  refine ⟨r,(uneven hk qd qn r len (by omega)).mpr ⟨?_,?_⟩⟩
  · simpa only [show 2*(k+1)=2*k+2 by omega] using a
  rw [rel,←same_mod]
  have s : 2*(j+1)=2*(j+1-1)+1+1 := by omega
  rw [s] at b
  exact LUGlue.lower (LUGlue.lower b)

lemma compose [Fintype F] (a : arm k p A E R) (b : arm j t B H T)
    (hy : y≠0) (hz : z≠0) (hc : c≠0)
    (sum : let g := X^k+p
           let h := X^j+t
           let S := X*g+C y*E
           let V := X*h+C z*H
           X^(k+1+(j+1))=S*V+(A+C y*R)*V+(B+C z*T)*S+C c*(X*g*h+h*A+g*B)) :
    ∃ (K : F) (Q : F[X]), K≠0 ∧ Q.Monic ∧ Q.natDegree=k+1+(j+1) ∧ bridge (k+1+(j+1)) K Q := by
  let g := X^k+p
  let h := X^j+t
  let S := X*g+C y*E
  let L := X*h+C z*H
  let D := S*L+C c*(X*g*h)
  let P := A+C y*R
  let N := B+C z*T
  let U := P*L+C c*h*A
  let V := N*S+C c*g*B
  let K := -(c*y*z)
  have kn : K≠0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hy) hz)
  have ms : S.Monic := (window a.1 a.2.2.1 y).1
  have ml : L.Monic := (window b.1 b.2.2.1 z).1
  have ds : S.natDegree=k+1 := (window a.1 a.2.2.1 y).2
  have dl : L.natDegree=j+1 := (window b.1 b.2.2.1 z).2
  have dd : (S*L).degree=↑(k+1+(j+1)) := by
    rw [degree_eq_natDegree (ms.mul ml).ne_zero,natDegree_mul ms.ne_zero ml.ne_zero,ds,dl]
  have lo : (C c*(X*g*h)).degree < (S*L).degree := by
    rw [dd,degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hc)
      (mul_ne_zero (mul_ne_zero X_ne_zero (mon a.1).1.ne_zero) (mon b.1).1.ne_zero))]
    apply WithBot.coe_lt_coe.mpr
    rw [natDegree_mul (C_ne_zero.mpr hc) (mul_ne_zero (mul_ne_zero X_ne_zero (mon a.1).1.ne_zero)
      (mon b.1).1.ne_zero),natDegree_C,natDegree_mul (mul_ne_zero X_ne_zero (mon a.1).1.ne_zero)
      (mon b.1).1.ne_zero,natDegree_mul X_ne_zero (mon a.1).1.ne_zero,natDegree_X,(mon a.1).2,(mon b.1).2]
    exact_mod_cast (by omega : 0+(1+k+j) < k+1+(j+1))
  have md : D.Monic := (ms.mul ml).add_of_left lo
  have de : D.degree=↑(k+1+(j+1)) := (degree_add_eq_left_of_degree_lt lo).trans dd
  have dg := natDegree_eq_of_degree_eq_some de
  have left : X*g*P-A*S=C y := by
    unfold P S g
    linear_combination C y*a.2.2.2.1
  have right : X*h*N-B*L=C z := by
    unfold N L h
    linear_combination C z*b.2.2.2.1
  have eq : X^(k+1+(j+1))=D+U+V := by
    dsimp only at sum
    dsimp only [U,V,P,N,D,L,S,g,h]
    rw [sum];ring
  have dv : D ∣ X*U*V-C K := by
    refine ⟨X*P*N+C c*A*B,?_⟩
    unfold U V D K
    rw [map_neg,map_mul,map_mul,show C c*C y*C z=C c*(X*g*P-A*S)*(X*h*N-B*L) by rw [left,right]]
    ring
  have a' : history (2*(k+1)) D U := by
    apply front (z:=z) a b hy de
    change X*g*U-C y*L=D*A
    unfold U D
    linear_combination L*left
  have b' : history (2*(j+1)) D V := by
    apply front (z:=y) b a hz (de.trans (by rw [Nat.add_comm]))
    change X*h*V-C z*S=D*B
    unfold V D
    linear_combination S*right
  refine ⟨K,D,kn,md,dg,(lu_central_bridge_iff (by omega) de).mp ⟨U,?_⟩⟩
  exact put kn dg md.ne_zero rfl dv eq a' b'

lemma diff {i : ℕ} (mp : f.Monic) (dp : f.natDegree=i) :
    Low (X^i-f) i := by
  apply Low.drop (sub_low (low_of_deg (by rw [natDegree_X_pow];omega)) (low_of_deg (by omega)))
  rw [coeff_sub,coeff_X_pow_self,←dp,mp.coeff_natDegree,sub_self]

lemma shift0 (m r : ℕ) (Q U T : F[X]) :
    prior m r Q U ↔ prior m r Q (U+Q*T) := by
  rw [prior,prior,show X^m-(U+Q*T)=X^m-U+Q*(-T) by ring]
  exact and_congr (same_mod ..) (same_mod ..)

lemma takeLow {r : ℕ} (qn : Q≠0) (qd : Q.natDegree=m)
    (root : Q ∣ X*U*(X^m-U)-C K) (pass : prior m r Q U) :
    ∃ V : F[X], Low V m ∧ Q ∣ X*V*(X^m-V)-C K ∧ prior m r Q V := by
  obtain ⟨a,u⟩ := LUPoly.rem U Q
  have lo : Low (U%Q) m := by
    apply (degree_lt_iff_coeff_zero ..).mp
    rw [←qd,←degree_eq_natDegree qn]
    exact degree_mod_lt _ qn
  refine ⟨U+Q*(-a),by rwa [show U+Q*(-a)=U%Q by linear_combination u],?_,(shift0 m r Q U (-a)).mp pass⟩
  obtain ⟨b,t⟩ := root
  exact ⟨b-X*a*(X^m-2*U+Q*a),by linear_combination t⟩

lemma paired [Fintype F] (hk : K≠0) (mq : Q.Monic) (qd : Q.natDegree=m)
    (len : k+1+(j+1)=m)
    (root : Q ∣ X*U*(X^m-U)-C K) (pass : prior m (m-1) Q U) :
    ∃ Y Z : F[X], Low Y m ∧ Low Z m ∧ X^m=Q+Y+Z ∧ Q ∣ X*Y*Z-C K ∧
      history (2*k+2) Q Y ∧ history (2*j+2) Q Z := by
  obtain ⟨Y,lo,r,u⟩ := takeLow mq.ne_zero qd root pass
  let Z := X^m-Q-Y
  have t : Q ∣ X*(X^m-Y)*(X^m-(X^m-Y))-C K := by
    convert r using 1;ring
  have v : prior m (m-1) Q (X^m-Y) := ⟨u.2,by rw [sub_sub_cancel];exact u.1⟩
  have p := (uneven hk qd mq.ne_zero t (by omega : j+1+(k+1)=m) (by omega)).mp v
  refine ⟨Y,Z,lo,sub_low (diff mq qd) lo,by unfold Z;ring,?_,
    ((uneven hk qd mq.ne_zero r len (by omega)).mp u).1,?_⟩
  · obtain ⟨b,t⟩ := r
    exact ⟨b-X*Y,by unfold Z;linear_combination t⟩
  rw [show Z=X^m-Y+Q*(-1) by unfold Z;ring,←same_mod]
  exact p.1

lemma localData [Fintype F] (mq : Q.Monic) (qd : Q.natDegree=m) (len : k+1+(j+1)=m)
    (lo : Low U m) (pass : history (2*k+2) Q U) :
    ∃ p A f : F[X], Low p k ∧ Low A (k+1) ∧ history (2*k+1) (X*(X^k+p)) A ∧
      X*(X^k+p)*U-f=Q*A ∧ Low f (j+1+1) ∧ f.coeff (j+1)≠0 := by
  have l : Q.degree=↑m := (degree_eq_natDegree mq.ne_zero).trans (by rw [qd])
  have pre : splitTest Q (X*U) k := by
    have c := (LUGlue.lower pass).2
    rwa [show (2*k+1)/2=k by omega] at c
  obtain ⟨f,p,hf,hp,dv⟩ := LUHeads.solve l pre (by omega : j+1+1+k=m)
  have top := (extension pre (by omega : j+1+1+k=Q.natDegree) hf hp dv).mp (by
    have c := pass.2
    rwa [show (2*k+2)/2=k+1 by omega] at c)
  obtain ⟨A,eq⟩ := dvd_neg.mpr dv
  have id : X*(X^k+p)*U-f=Q*A := by rw [←eq];ring
  have nw : X*(X^k+p)≠0 := mul_ne_zero X_ne_zero (mon hp).1.ne_zero
  have wd : (X*(X^k+p)).natDegree=k+1 := by
    rw [natDegree_mul X_ne_zero (mon hp).1.ne_zero,natDegree_X,(mon hp).2,Nat.add_comm]
  refine ⟨p,A,f,hp,?_,?_,id,hf,top⟩
  · by_cases z : A=0
    · intro i _;simp [z]
    have h : Low (Q*A) (k+1+m) := by
      rw [←id]
      exact sub_low (mul_low wd.le lo) (hf.mono (by omega))
    have h' := h.deg (mul_ne_zero mq.ne_zero z)
    rw [natDegree_mul mq.ne_zero z,qd] at h'
    exact low_of_deg (by omega)
  apply (same_history l ((degree_eq_natDegree nw).trans (by rw [wd]))
    (by omega) (by omega) ?_).mp (LUGlue.lower pass)
  rw [show X*(X^k+p)*U-A*Q=f by linear_combination id]
  exact hf.mono (by omega)

lemma unitTop {i : ℕ} (mc : g.Monic) (dc : g.natDegree=i) (low : Low f (i+1))
    (top : f.coeff i=y) (hy : y≠0) :
    ∃ E : F[X], Low E i ∧ f=C y*g+E := by
  refine ⟨f-C y*g,?_,by ring⟩
  apply Low.drop (sub_low low (markLow mc dc hy).1)
  rw [coeff_sub,top,coeff_C_mul,←dc,mc.coeff_natDegree,mul_one,sub_self]

lemma productTop (mq : Q.Monic) (qd : Q.natDegree=m) (len : k+1+(j+1)=m)
    (mg : g.Monic) (dg : g.natDegree=k) (mh : h.Monic) (dh : h.natDegree=j)
    (lf : Low f (j+1+1)) (lw : Low w (k+1+1)) (tf : f.coeff (j+1)=y)
    (tw : w.coeff (k+1)=z) (hy : y≠0) (hz : z≠0)
    {D : F[X]} (e : f*w-C K*(X*g*h)=Q*D) : D=C (y*z) := by
  obtain ⟨P,hp,ef⟩ := unitTop (monic_X_pow (j+1)) (natDegree_X_pow _) lf tf hy
  obtain ⟨N,hn,ew⟩ := unitTop (monic_X_pow (k+1)) (natDegree_X_pow _) lw tw hz
  have nf : f≠0 := by intro t;rw [t,coeff_zero] at tf;exact hy tf.symm
  have df : f.natDegree ≤ j+1 := by have := lf.deg nf;omega
  have dck : (C K*(X*g*h)).natDegree < m := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C,natDegree_mul (mul_ne_zero X_ne_zero mg.ne_zero) mh.ne_zero,
      natDegree_mul X_ne_zero mg.ne_zero,natDegree_X,dg,dh]
    omega
  have u : Low (Q*(D-C (y*z))) m := by
    rw [show Q*(D-C (y*z)) = f*N+C z*X^(k+1)*P+C (y*z)*(X^m-Q)-C K*(X*g*h) by
      rw [map_mul,show X^m=(X:F[X])^(k+1)*X^(j+1) by rw [←pow_add,len]]
      linear_combination -e + f*ew + C z*X^(k+1)*ef]
    have dz : (C z*X^(k+1)).natDegree=k+1 := by
      rw [natDegree_mul (C_ne_zero.mpr hz) (monic_X_pow _).ne_zero,natDegree_C,natDegree_X_pow,zero_add]
    exact sub_low (add_low (add_low ((mul_low df hn).mono (by omega)) ((mul_low dz.le hp).mono (by omega)))
      ((mul_low (natDegree_C _).le (diff mq qd)).mono (by omega))) (low_of_deg dck)
  by_contra z
  have b := u.deg (mul_ne_zero mq.ne_zero (sub_ne_zero.mpr z))
  rw [natDegree_mul mq.ne_zero (sub_ne_zero.mpr z),qd] at b
  omega

lemma recover (hp : Low p k) (la : Low A (k+1))
    (pa : history (2*k+1) (X*(X^k+p)) A)
    (lw : Low w (k+1+1)) (tw : w.coeff (k+1)=z) (hy : y≠0) (hz : z≠0)
    (dvd : X*(X^k+p) ∣ C (y*z)+A*w) :
    ∃ E R : F[X], arm k p A E R ∧ w=C z*(X*(X^k+p)+C y*E) := by
  let W := X*(X^k+p)
  have mc : W.Monic := monic_X.mul (mon hp).1
  have dc : W.natDegree=k+1 := by
    unfold W;rw [natDegree_mul X_ne_zero (mon hp).1.ne_zero,natDegree_X,(mon hp).2,Nat.add_comm]
  obtain ⟨N,hn,e⟩ := unitTop mc dc lw tw hz
  let E := C (y*z)⁻¹*N
  have cancel : C (y*z)*C (y*z)⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ (mul_ne_zero hy hz),map_one]
  have w' : w=C z*(W+C y*E) := by
    unfold E
    rw [e]
    rw [map_mul] at cancel
    linear_combination -N*cancel
  obtain ⟨J,v⟩ := dvd
  change C (y*z)+A*w=W*J at v
  rw [w'] at v
  let R := C (y*z)⁻¹*(J-A*C z)
  refine ⟨E,R,⟨hp,la,(mul_low (natDegree_C _).le hn).mono (by omega),?_,pa⟩,w'⟩
  change W*R=1+A*E
  unfold R
  rw [map_mul] at v cancel
  linear_combination -C (y*z)⁻¹*v + (1+A*E)*cancel

lemma separate [Fintype F] (hk : K≠0) (mq : Q.Monic) (qd : Q.natDegree=m)
    (len : k+1+(j+1)=m) (br : bridge m K Q) : fits F k j := by
  have l : Q.degree=↑m := (degree_eq_natDegree mq.ne_zero).trans (by rw [qd])
  obtain ⟨U,r,u⟩ := (lu_central_bridge_iff (by omega) l).mpr br
  obtain ⟨Y,Z,ly,lz,sum,⟨I,root⟩,py,pz⟩ := paired hk mq qd len r u
  obtain ⟨p,A,f,hp,la,pa,eq,lf,hy⟩ := localData mq qd len ly py
  obtain ⟨t,B,w,ht,lb,pb,op,lw,hz⟩ := localData mq qd (by omega : j+1+(k+1)=m) lz pz
  let g := X^k+p
  let h := X^j+t
  let y := f.coeff (j+1)
  let z := w.coeff (k+1)
  let D := X*g*h*I-X*g*B*Y-X*h*A*Z+Q*A*B
  have norm : f*w-C K*(X*g*h)=Q*D := by
    change X*g*Y-f=Q*A at eq
    change X*h*Z-w=Q*B at op
    unfold D
    linear_combination X*g*h*root - w*eq - (X*g*Y-Q*A)*op
  have d : D=C (y*z) :=
    productTop mq qd len (mon hp).1 (mon hp).2 (mon ht).1 (mon ht).2 lf lw rfl rfl hy hz norm
  have left : X*g ∣ C (y*z)+A*w := by
    rw [←d]
    refine ⟨h*I-B*Y,?_⟩
    unfold D
    change X*h*Z-w=Q*B at op
    linear_combination -A*op
  have right : X*h ∣ C (z*y)+B*f := by
    rw [mul_comm z y,←d]
    refine ⟨g*I-A*Z,?_⟩
    unfold D
    change X*g*Y-f=Q*A at eq
    linear_combination -B*eq
  obtain ⟨E,R,a,w'⟩ := recover hp la pa lw rfl hy hz left
  obtain ⟨H,T,b,f'⟩ := recover ht lb pb lf rfl hz hy right
  let c := -K/(y*z)
  have cn : c≠0 := div_ne_zero (neg_ne_zero.mpr hk) (mul_ne_zero hy hz)
  have ck : C (y*z)*C c= -C K := by
    rw [←map_mul,show y*z*c= -K by unfold c;exact mul_div_cancel₀ _ (mul_ne_zero hy hz),map_neg]
  let S := X*g+C y*E
  let L := X*h+C z*H
  change w=C z*S at w'
  change f=C y*L at f'
  have q : Q=S*L+C c*(X*g*h) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero hy hz))
    rw [d,f',w'] at norm
    rw [map_mul] at norm ck ⊢
    linear_combination -norm - (X*g*h)*ck
  have yp : Y=(A+C y*R)*L+C c*h*A := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (mon hp).1.ne_zero)
    change X*g*Y-f=Q*A at eq
    rw [f',q] at eq
    change X*g*Y=X*g*_
    have ar : X*g*R=1+A*E := a.2.2.2.1
    unfold S at eq
    linear_combination eq-C y*L*ar
  have zp : Z=(B+C z*T)*S+C c*g*B := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (mon ht).1.ne_zero)
    change X*h*Z-w=Q*B at op
    rw [w',q] at op
    change X*h*Z=X*h*_
    have bt : X*h*T=1+B*H := b.2.2.2.1
    unfold L at op
    linear_combination op-C z*S*bt
  refine ⟨p,A,E,R,t,B,H,T,y,z,c,a,b,hy,hz,cn,?_⟩
  change X^(k+1+(j+1))=S*L+(A+C y*R)*L+(B+C z*T)*S+C c*(X*g*h+h*A+g*B)
  rw [len,sum,q,yp,zp]
  ring
end LUJoined

open LUJoined in
theorem lu_girth_two_arms_iff {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (k j : ℕ) :
    let n := 2*(k+1+(j+1))+1
    ((lazebnik_ustimenko_lambda_graph F (2*n-4)).girth = 2*n ↔ fits F k j) ∧
    (fits F k j → (lazebnik_ustimenko_lambda_graph F (2*n-5)).girth = 2*n) := by
  let m := k+1+(j+1)
  have a := lu_girth_central_bridge_iff h2 m (by unfold m;omega)
  have f : fits F k j ↔ ∃ (K : F) (Q : Polynomial F), K≠0 ∧ Q.Monic ∧
      Q.natDegree=m ∧ LUGlue.bridge m K Q := by
    constructor
    · rintro ⟨p,A,E,R,t,B,H,T,y,z,c,u,v,hy,hz,hc,s⟩
      exact compose u v hy hz hc s
    rintro ⟨K,Q,hk,mq,qd,br⟩
    exact separate hk mq qd rfl br
  exact ⟨a.1.trans f.symm,fun h => a.2 (f.mp h)⟩
